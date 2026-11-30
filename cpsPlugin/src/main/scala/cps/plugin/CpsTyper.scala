package cps.plugin

import scala.annotation.constructorOnly
import scala.annotation.tailrec
import scala.collection.mutable

import dotty.tools.dotc.ast.{tpd, untpd, Trees}
import dotty.tools.dotc.core.*
import dotty.tools.dotc.core.Constants.Constant
import dotty.tools.dotc.core.Contexts.*
import dotty.tools.dotc.core.Decorators.*
import dotty.tools.dotc.core.Flags.*
import dotty.tools.dotc.core.Names.*
import dotty.tools.dotc.core.NameOps.*
import dotty.tools.dotc.core.StdNames.*
import dotty.tools.dotc.core.Symbols.*
import dotty.tools.dotc.core.TypeComparer.CompareResult
import dotty.tools.dotc.core.Types.*
import dotty.tools.dotc.report
import dotty.tools.dotc.typer.{ForceDegree, Linter, ProtoTypes, Typer}
import dotty.tools.dotc.typer.Inferencing.*
import dotty.tools.dotc.typer.Nullables.*
import dotty.tools.dotc.typer.ProtoTypes.*
import dotty.tools.dotc.util.Spans.Span
import dotty.tools.dotc.util.{Property, SimpleIdentityMap, SrcPos}

object CpsTyper:
  private val CpsFrameKey = new Property.Key[CpsFrame]
  private val ActiveFramesKey = new Property.Key[List[CpsFrame]]
  private val TailTreeKey = new Property.Key[untpd.Tree]
  private val InTailAdaptKey = new Property.Key[java.lang.Boolean]
  private val DefDefRhsKey = new Property.Key[untpd.Tree]
  private val CaseBodyKey = new Property.Key[untpd.Tree]
  private val CaseGuardKey = new Property.Key[untpd.Tree]
  private val CaseValuePtKey = new Property.Key[Type]
  private val ApplyWatchersKey = new Property.Key[List[ApplyWatcher]]
  private val InShiftArgKey = new Property.Key[java.lang.Boolean]
  private val SpecArgKey = new Property.Key[untpd.Tree]

  /** An entry accumulated inside a [[CpsFrame]] in strict left-to-right
   *  evaluation order. Each entry records the [[TyperState]] in which it was
   *  produced so entries from uncommitted speculative typing (`tryEither`)
   *  are automatically discarded.
   */
  sealed trait FrameEntry:
    def typerState: TyperState
    def withTyperState(ts: TyperState): FrameEntry
    def definedSym(using Context): Symbol
    def rhsTrees(using Context): List[tpd.Tree]

  object FrameEntry:
    /** A non-tail `CPS[M, A]` expression unwrapped to a fresh synthetic symbol. */
    final case class Bind(
        paramSym: TermSymbol,
        cpsExpr: tpd.Tree,
        mType: Type,
        aType: Type,
        typerState: TyperState
    ) extends FrameEntry:
      def withTyperState(ts: TyperState): FrameEntry = copy(typerState = ts)
      def definedSym(using Context): Symbol = paramSym
      def rhsTrees(using Context): List[tpd.Tree] = List(cpsExpr)

    /** A pure/effectful value lifted to a `val` before a later `Bind` to
     *  preserve strict left-to-right call-by-value evaluation order.
     */
    final case class Val(
        vdef: tpd.ValDef,
        typerState: TyperState
    ) extends FrameEntry:
      def withTyperState(ts: TyperState): FrameEntry = copy(typerState = ts)
      def definedSym(using Context): Symbol = vdef.symbol
      def rhsTrees(using Context): List[tpd.Tree] = List(vdef.rhs)

    /** A block statement interleaved with `Bind`s in source order. */
    final case class Stat(
        stat: tpd.Tree,
        typerState: TyperState
    ) extends FrameEntry:
      def withTyperState(ts: TyperState): FrameEntry = copy(typerState = ts)
      def definedSym(using Context): Symbol = stat match
        case dt: tpd.DefTree => dt.symbol
        case _               => NoSymbol
      def rhsTrees(using Context): List[tpd.Tree] = List(stat)

  /** An entry captured during non-committable speculative typing (`explore`),
   *  tagged with the argument AST being typed so if `FunProto.cacheTypedArg`
   *  reuses the typed tree for the winning overload, the exact entry slice
   *  can be promoted into `frame.entries` in order.
   */
  final case class SpecEntry(entry: FrameEntry, specArg: untpd.Tree)

  final class CpsFrame(
      val owner: Symbol,
      val rootTs: TyperState,
      val expectedCps: Option[(Type, Type)],
      val allowCpsResult: Boolean = false,
      val inheritedMHint: Type = NoType
  ):
    val entries = new mutable.ListBuffer[FrameEntry]
    val specEntries = new mutable.ListBuffer[SpecEntry]
    val bindSyms = new mutable.HashSet[Symbol]
    val specBindSyms = new mutable.HashSet[Symbol]
    val lockedAnswerVars = new mutable.HashSet[TypeVar]
    val returnPositions = new mutable.ListBuffer[(SrcPos, TyperState)]
    val reportedReturnSpans = new mutable.HashSet[Span]
    private var nextId: Int = 0

    def freshBindName(): TermName =
      nextId += 1
      termName(s"cps$$$nextId")

    def freshValName(): TermName =
      nextId += 1
      termName(s"cpsEv$$$nextId")

    def isCommittedTo(entryTs: TyperState, targetTs: TyperState): Boolean =
      entryTs.eq(targetTs) || entryTs.uncommittedAncestor.eq(targetTs.uncommittedAncestor)

    def bufLength(comm: Boolean): Int =
      if comm then entries.length else specEntries.length

    def pushEntry(e: FrameEntry, comm: Boolean, specArg: untpd.Tree): Unit =
      if comm then entries += e
      else specEntries += SpecEntry(e, specArg)

    def insertEntries(idx: Int, es: List[FrameEntry], comm: Boolean, specArg: untpd.Tree): Unit =
      if comm then
        val safeIdx = math.min(math.max(0, idx), entries.length)
        entries.insertAll(safeIdx, es)
      else
        val safeIdx = math.min(math.max(0, idx), specEntries.length)
        specEntries.insertAll(safeIdx, es.map(SpecEntry(_, specArg)))

    def activeBindCountSince(mark: Int, curTs: TyperState, comm: Boolean = true): Int =
      activeBindCountInRange(mark, bufLength(comm), curTs, comm)

    def activeBindCountInRange(start: Int, end: Int, curTs: TyperState, comm: Boolean = true): Int =
      var count = 0
      var i = math.max(0, start)
      if comm then
        val limit = math.min(end, entries.length)
        while i < limit do
          entries(i) match
            case b: FrameEntry.Bind if isCommittedTo(b.typerState, curTs) => count += 1
            case _ => ()
          i += 1
      else
        val limit = math.min(end, specEntries.length)
        while i < limit do
          specEntries(i).entry match
            case b: FrameEntry.Bind if isCommittedTo(b.typerState, curTs) => count += 1
            case _ => ()
          i += 1
      count

    def committedEntries(targetTs: TyperState): List[FrameEntry] =
      entries.iterator.filter(e => isCommittedTo(e.typerState, targetTs)).toList

    def truncateTo(mark: Int, comm: Boolean = true): Unit =
      if comm then
        if entries.length > mark then entries.remove(mark, entries.length - mark)
      else
        if specEntries.length > mark then specEntries.remove(mark, specEntries.length - mark)

    def removeEntry(e: FrameEntry, comm: Boolean): Unit =
      if comm then
        val idx = entries.indexWhere(_.eq(e))
        if idx >= 0 then entries.remove(idx)
      else
        val idx = specEntries.indexWhere(_.entry.eq(e))
        if idx >= 0 then specEntries.remove(idx)

  /** Tracks `frame.entries` positions for arguments of an active `typedApply`
   *  so earlier non-trivial receiver/arguments can be lifted right before the
   *  first subsequent argument that pushes a `Bind`.
   */
  final class ApplyWatcher(
      val funTree: untpd.Tree,
      val argTrees: IndexedSeq[untpd.Tree]
  ):
    val argStartIdx: Array[Int] = Array.fill(argTrees.length)(-1)
    val argHasBinds: Array[Boolean] = Array.fill(argTrees.length)(false)

    def indexOfArg(tree: untpd.Tree): Int =
      var i = 0
      val len = argTrees.length
      while i < len do
        val at = argTrees(i)
        if at.eq(tree) then return i
        at match
          case untpd.NamedArg(_, rhs) if rhs.eq(tree) => return i
          case _ => ()
        i += 1
      -1

/** Single-pass selective CPS typer.
 *
 *  Instead of raising exceptions to backtrack and re-type untyped trees,
 *  each delimited region (`def`, lambda, `if`/`match` branch, `CPS`-typed
 *  argument such as `reset { ... }`) opens a [[CpsTyper.CpsFrame]].
 *
 *  - Non-tail `CPS[M, A]` expressions unwrap immediately in [[adapt]] by
 *    allocating a fresh placeholder symbol `x: A`, recording a `Bind` in the
 *    current frame, and returning `ref(x)`.
 *  - Strict left-to-right CBV order is preserved in [[typedApply]] and
 *    [[typedBlock]] by interleaving statements and lifting earlier non-trivial
 *    receivers/arguments right before subsequent `Bind`s.
 *  - On frame exit, [[closeFrame]] computes the tower answer-type join across
 *    all `Bind`s (and tail/expected type), inserts recursive `CPS.lift` calls
 *    for strict suffixes, and folds right-to-left into `flatMap` / `shiftUnit`
 *    with proper symbol substitution and `changeOwner`.
 */
class CpsTyper(@constructorOnly nestingLevel: Int = 0) extends Typer(nestingLevel):
  import CpsTyper.*
  import tpd.TreeOps

  override def newLikeThis(nestingLevel: Int): Typer = new CpsTyper(nestingLevel)

  // ---------------------------------------------------------------------------
  // CPS runtime symbol and type helpers
  // ---------------------------------------------------------------------------

  private def cpsModule(using Context): Symbol =
    getModuleIfDefined("cps.CPS")

  /** Typed reference to `object cps.CPS` rooted at `package cps` (going through
   *  `CPS$package` when `object CPS` is the companion of a top-level `opaque type`),
   *  so its prefix is always an external `TermRef` rather than `ThisType(CPS$package)`.
   */
  private def cpsModuleRef(span: Span)(using Context): tpd.Tree =
    val mod = cpsModule
    if mod.owner.is(Package) then
      tpd.ref(mod).withSpan(span)
    else
      tpd.ref(mod.owner.sourceModule).withSpan(span).select(mod).withSpan(span)

  /** External opaque type constructor `cps.CPS` with external `TermRef` prefix
   *  so Dotty never treats it as transparent inside `dealias`.
   */
  private def cpsTypeCon(using Context): Type =
    val mod = cpsModule
    if !mod.exists then NoType
    else if mod.owner.is(Package) then
      val csym = mod.owner.info.member(typeName("CPS")).symbol
      if csym.exists then csym.typeRef else NoType
    else
      val pkgObj = mod.owner.sourceModule
      val csym = mod.owner.info.member(typeName("CPS")).symbol
      if csym.exists then TypeRef(pkgObj.termRef, csym) else NoType

  private def cpsClass(using Context): Symbol =
    val tc = cpsTypeCon
    if tc.exists then tc.typeSymbol
    else NoSymbol

  private def cpsApplied(m: Type, a: Type)(using Context): Type =
    cpsTypeCon.appliedTo(List(m, a))

  private def uncpsClass(using Context): Symbol =
    getClassIfDefined("cps.uncps")

  private def isUncpsAnnotated(tp: Type)(using Context): Boolean =
    val ucls = uncpsClass
    if !ucls.exists || !tp.exists then false
    else
      def loop(t: Type): Boolean = t.dealiasKeepAnnots match
        case AnnotatedType(parent, annot) =>
          annot.symbol == ucls || loop(parent)
        case _ => false
      loop(tp) || loop(tp.widen)

  private def extractCps(tp: Type)(using Context): Option[(Type, Type)] =
    val ccls = cpsClass
    if !ccls.exists || !tp.exists || tp.isError || tp.isInstanceOf[ProtoType] then None
    else
      tp.widen.dealias match
        case AppliedType(tycon, List(m, a)) if tycon.typeSymbol == ccls =>
          Some((m, a))
        case _ => None

  /** Like [[extractCps]], but also recognizes an uninstantiated `TypeVar` whose
   *  lower bound is already `CPS[M, A]` (e.g. a nested unannotated `reset { ... }`
   *  returning `?M_in` with `CPS[M, A] <: ?M_in`).
   */
  private def extractCpsOrLowerBound(tp: Type)(using Context): Option[(Type, Type)] =
    extractCps(tp).orElse {
      if !tp.exists || tp.isError || tp.isInstanceOf[ProtoType] then None
      else
        tp.widen.dealias match
          case tv: TypeVar if !tv.isInstantiated =>
            extractCps(TypeComparer.bounds(tv.origin).lo)
          case _ => None
    }

  private def extractExpectedCps(pt: Type)(using Context): Option[(Type, Type)] =
    if !pt.exists || pt.isError || pt.isInstanceOf[ProtoType] then None
    else extractCps(pt)

  private def isTypeOrPattern(using Context): Boolean =
    ctx.mode.is(Mode.Type) || ctx.mode.is(Mode.Pattern)

  private def currentFrame(using Context): Option[CpsFrame] =
    ctx.property(CpsFrameKey)

  private def tailTarget(tree: untpd.Tree): untpd.Tree = tree match
    case untpd.Parens(inner) => tailTarget(inner)
    case _                   => tree

  private def isTailTree(tree: untpd.Tree)(using Context): Boolean =
    ctx.property(TailTreeKey).exists(tt => tt.eq(tree) || tt.eq(tailTarget(tree)))

  private def inTailAdapt(using Context): Boolean =
    ctx.property(InTailAdaptKey).exists(_.booleanValue())

  private def withoutTailTree(using Context): Context =
    ctx.withProperty(TailTreeKey, None).withProperty(InTailAdaptKey, None)

  private def withTailTree(tree: untpd.Tree)(using Context): Context =
    ctx.withProperty(TailTreeKey, Some(tailTarget(tree))).withProperty(InTailAdaptKey, None)

  // ---------------------------------------------------------------------------
  // CPS tower suffix join and lifting helpers
  // ---------------------------------------------------------------------------

  /** True if `mSub` is a strict or non-strict tower suffix of `mTarget`,
   *  where `CPS[M_outer, R_inner]` has suffix `M_outer`.
   */
  private def isSuffix(mSub: Type, mTarget: Type)(using Context): Boolean =
    val sub = mSub.dealias
    val tgt = mTarget.dealias
    if sub =:= tgt then true
    else
      extractCps(tgt) match
        case Some((mOuter, _)) => isSuffix(sub, mOuter)
        case None              => false

  /** True if `mSub` is a strict tower suffix of `mTarget` (strictly shallower). */
  private def isStrictSuffix(mSub: Type, mTarget: Type)(using Context): Boolean =
    val sub = mSub.dealias
    val tgt = mTarget.dealias
    if sub frozen_=:= tgt then false
    else
      extractCps(tgt) match
        case Some((mOuter, _)) => isSuffix(sub, mOuter)
        case None              => false

  /** Join two answer types in the CPS hierarchy using suffix compatibility.
   *  Unifies type variables when possible, otherwise picks the deeper tower
   *  type if one is a suffix of the other.
   */
  private def suffixJoin(m1: Type, m2: Type, pos: SrcPos)(using Context): Type =
    val t1 = m1.dealias
    val t2 = m2.dealias
    if t1 =:= t2 then t1.dealias
    else if isSuffix(t1, t2) then t2.dealias
    else if isSuffix(t2, t1) then t1.dealias
    else
      report.error(s"Incompatible CPS answer types: ${t1.show} and ${t2.show}", pos)
      t1

  /** Construct `cps.CPS.shiftUnit[mType, aWiden](expr)`. */
  private def makeShiftUnit(mType: Type, expr: tpd.Tree)(using Context): tpd.Tree =
    val mod = cpsModule
    val suSym = mod.info.member(termName("shiftUnit")).symbol
    val aWiden = expr.tpe.widen
    val mTpt = tpd.TypeTree(mType, inferred = true).withSpan(expr.span)
    val aTpt = tpd.TypeTree(aWiden, inferred = true).withSpan(expr.span)
    val sel = cpsModuleRef(expr.span).select(suSym).withSpan(expr.span)
    tpd.TypeApply(sel, List(mTpt, aTpt)).withSpan(expr.span)
      .appliedTo(expr).withSpan(expr.span)

  /** Recursively wrap `cpsExpr: CPS[M_cur, A]` with `cps.CPS.lift` until its
   *  answer type reaches `mTarget`.
   */
  private def liftTo(cpsExpr: tpd.Tree, mTarget: Type)(using Context): tpd.Tree =
    extractCps(cpsExpr.tpe) match
      case Some((mCur, aCur)) =>
        if mCur =:= mTarget then cpsExpr
        else
          extractCps(mTarget) match
            case Some((mOuter, rInner)) =>
              val inner = liftTo(cpsExpr, mOuter)
              val mod = cpsModule
              val liftSym = mod.info.member(termName("lift")).symbol
              val aWiden = aCur.widen
              val r1Tpt = tpd.TypeTree(rInner, inferred = true).withSpan(cpsExpr.span)
              val r2Tpt = tpd.TypeTree(mOuter, inferred = true).withSpan(cpsExpr.span)
              val aTpt = tpd.TypeTree(aWiden, inferred = true).withSpan(cpsExpr.span)
              val sel = cpsModuleRef(cpsExpr.span).select(liftSym).withSpan(cpsExpr.span)
              tpd.TypeApply(sel, List(r1Tpt, r2Tpt, aTpt)).withSpan(cpsExpr.span)
                .appliedTo(inner).withSpan(cpsExpr.span)
            case None =>
              cpsExpr
      case None =>
        cpsExpr

  /** Construct `liftedCps.flatMap((p: aWiden) => body)` with clean symbol
   *  substitution and owner reparenting.
   */
  private def makeFlatMap(
      liftedCps: tpd.Tree,
      paramSym: TermSymbol,
      aType: Type,
      body: tpd.Tree,
      mJoin: Type,
      frameOwner: Symbol
  )(using Context): tpd.Tree =
    val ownerCtx = ctx.withOwner(frameOwner)
    inContext(ownerCtx) {
      val aWiden = aType.widen
      val bWiden = extractCps(body.tpe).map(_._2.widen).getOrElse(body.tpe.widen)
      val resCpsType = cpsApplied(mJoin, bWiden)
      val mt = MethodType(List(paramSym.name), List(aWiden), resCpsType)
      val meth = newAnonFun(frameOwner, mt, coord = liftedCps.span)
      val closure = tpd.Closure(meth, tss => {
        val newParamSym = tss.head.head.symbol
        val body1 = body.subst(List(paramSym), List(newParamSym))
        body1.changeNonLocalOwners(meth)
      }).withSpan(liftedCps.span)

      val mod = cpsModule
      val fmSym = mod.info.member(termName("flatMapCps")).symbol
      val mTpt = tpd.TypeTree(mJoin, inferred = true).withSpan(liftedCps.span)
      val aTpt = tpd.TypeTree(aWiden, inferred = true).withSpan(liftedCps.span)
      val bTpt = tpd.TypeTree(bWiden, inferred = true).withSpan(liftedCps.span)
      val sel = cpsModuleRef(liftedCps.span).select(fmSym).withSpan(liftedCps.span)
      tpd.TypeApply(sel, List(mTpt, aTpt, bTpt)).withSpan(liftedCps.span)
        .appliedToArgs(List(liftedCps, closure)).withSpan(liftedCps.span)
    }

  /** Fold all committed entries of `frame` around `tailTree`. */
  private def closeFrame(frame: CpsFrame, tailTree: tpd.Tree)(using Context): tpd.Tree =
    val entries = frame.committedEntries(frame.rootTs)
    val binds = entries.collect { case b: FrameEntry.Bind => b }
    val ownerCtx = ctx.withOwner(frame.owner)

    inContext(ownerCtx) {
      if binds.isEmpty then
        // Defensive: no binds, so no statements should remain; handle pure/CPS tail
        val tree0 =
          val stats = entries.collect {
            case FrameEntry.Stat(s, _) => s
            case FrameEntry.Val(v, _)  => v
          }
          if stats.isEmpty then tailTree
          else tpd.Block(stats, tailTree).withSpan(tailTree.span)

        extractCpsOrLowerBound(tree0.tpe) match
          case Some((mAct, _)) =>
            frame.expectedCps match
              case Some((mExp, _)) if isStrictSuffix(mAct, mExp) =>
                liftTo(tree0, mExp)
              case _ =>
                tree0
          case None =>
            frame.expectedCps match
              case Some((mExp, _)) if !tree0.tpe.isError =>
                makeShiftUnit(mExp, tree0)
              case _ =>
                tree0
      else
        // Compute joined answer type across all binds, tail, and expected CPS
        var mJoin = binds.head.mType
        for b <- binds.tail do
          mJoin = suffixJoin(mJoin, b.mType, b.cpsExpr.srcPos)

        val tailCpsOpt = extractCpsOrLowerBound(tailTree.tpe)
        tailCpsOpt.foreach { (mTail, _) =>
          mJoin = suffixJoin(mJoin, mTail, tailTree.srcPos)
        }

        frame.expectedCps.foreach { (mExp, _) =>
          mJoin = suffixJoin(mJoin, mExp, tailTree.srcPos)
        }

        // Check simple right-identity eta-reduction:
        //   Bind(x, e) immediately followed by pure tail `Ident(x)` => `liftTo(e, mJoin)`
        val (foldEntries, initialAcc) = (entries.lastOption, tailTree, tailCpsOpt) match
          case (Some(b: FrameEntry.Bind), id: tpd.Ident, None) if id.symbol == b.paramSym =>
            (entries.init, liftTo(b.cpsExpr, mJoin))
          case (_, _, Some(_)) =>
            (entries, liftTo(tailTree, mJoin))
          case (_, _, None) =>
            (entries, makeShiftUnit(mJoin, tailTree))

        var acc: tpd.Tree = initialAcc
        var pendingStats: List[tpd.Tree] = Nil

        for entry <- foldEntries.reverseIterator do
          entry match
            case FrameEntry.Stat(stat, _) =>
              pendingStats = stat :: pendingStats
            case FrameEntry.Val(vdef, _) =>
              pendingStats = vdef :: pendingStats
            case FrameEntry.Bind(paramSym, cpsExpr, _, aType, _) =>
              val body0 =
                if pendingStats.isEmpty then acc
                else
                  val locals = tpd.localSyms(pendingStats)
                  val blk = tpd.Block(pendingStats, acc).withSpan(acc.span)
                  ensureNoLocalRefs(blk, WildcardType, locals)
              pendingStats = Nil
              val lifted = liftTo(cpsExpr, mJoin)
              acc = makeFlatMap(lifted, paramSym, aType, body0, mJoin, frame.owner)

        if pendingStats.isEmpty then acc
        else
          val blk = tpd.Block(pendingStats, acc).withSpan(acc.span).changeNonLocalOwners(frame.owner)
          val locals = blk match
            case b: tpd.Block => tpd.localSyms(b.stats)
            case _            => Nil
          ensureNoLocalRefs(blk, WildcardType, locals)
    }

  /** Type `tree` inside a brand-new [[CpsFrame]] and fold it upon exit.
   *
   *  @param allowCpsResult True for control-flow branch frames (`if`/`match`)
   *    nested inside an outer `CpsFrame`, where a branch may produce `CPS[M, A]`
   *    under a non-CPS expected type `pt` as long as `A <:< pt` (the enclosing
   *    `if`/`match` will then unwrap into the outer frame).
   */
  private def inNewCpsFrame(
      tree: untpd.Tree,
      pt: Type,
      allowCpsResult: Boolean = false
  )(using Context): tpd.Tree =
    val expCps = extractExpectedCps(pt)
    // Control-flow child frames (`if`/`match`/`while`/`try`, where `allowCpsResult`)
    // inherit the enclosing frame's answer-type hint when they have no `expectedCps`
    // of their own, so unannotated `shift` / `getSt` / `forkCond` inside them infer M.
    val inherited =
      if currentFrame.isDefined && (allowCpsResult || expCps.exists((m, _) => m.dealias.isInstanceOf[TypeVar] && !isFullyDefined(m, ForceDegree.none))) then
        currentFrame.map(answerTypeHint).filter(_.ne(WildcardType)).getOrElse(NoType)
      else NoType
    val frame = new CpsFrame(ctx.owner, ctx.typerState, expCps, allowCpsResult, inherited)
    val activeFrames = frame :: ctx.property(ActiveFramesKey).getOrElse(Nil)
    val frameCtx = ctx
      .withProperty(CpsFrameKey, Some(frame))
      .withProperty(ActiveFramesKey, Some(activeFrames))
      .withProperty(TailTreeKey, Some(tailTarget(tree)))
      .withProperty(InTailAdaptKey, None)
      .withProperty(ApplyWatchersKey, None)
      .withProperty(SpecArgKey, None)
    val typedBody = typedExpr(tree, pt)(using frameCtx)
    val folded = closeFrame(frame, typedBody)
    if extractCps(folded.tpe).isDefined then
      for (pos, ts) <- frame.returnPositions if frame.isCommittedTo(ts, frame.rootTs) do
        if !frame.reportedReturnSpans.contains(pos.span) then
          report.error("`return` expressions are not supported inside CPS computations", pos)
          activeFrames.foreach(_.reportedReturnSpans += pos.span)
    if !allowCpsResult
      && pt.isValueType
      && extractExpectedCps(pt).isEmpty
      && extractCps(folded.tpe).isDefined
      && !isUncpsAnnotated(folded.tpe)
    then
      if pt.widen.isRef(defn.UnitClass) then
        report.error(
          s"Unhandled CPS computation of type ${folded.tpe.show} in Unit context (wrap with `reset` or annotate return type with `CPS`)",
          tree.srcPos
        )
        folded
      else
        super.adapt(folded, pt, ctx.typerState.ownedVars)
    else
      folded

  // ---------------------------------------------------------------------------
  // Frame boundaries: DefDef, ValDef (lazy), typedAheadExpr, CPS-typed args
  // ---------------------------------------------------------------------------

  private def shouldOpenOwnerFrame(tree: untpd.Tree)(using Context): Boolean =
    if !cpsClass.exists || isTypeOrPattern then false
    else if tree.isInstanceOf[untpd.DefTree] || tree.isInstanceOf[untpd.TypedSplice] then false
    else
      val owner = ctx.owner
      (owner.is(Method) && !owner.isConstructor && !owner.is(Accessor) && !owner.isScala2Macro) ||
      (owner.is(Lazy) && !owner.is(Module))

  override def typedAheadExpr(tree: untpd.Tree, pt: Type = WildcardType)(using Context): tpd.Tree =
    if shouldOpenOwnerFrame(tree) then
      typedAhead(tree, inNewCpsFrame(_, pt))
    else
      super.typedAheadExpr(tree, pt)

  override def typedDefDef(ddef: untpd.DefDef, sym: Symbol)(using Context): tpd.Tree =
    val canOpen =
      cpsClass.exists &&
      !sym.isConstructor &&
      !sym.is(Accessor) &&
      !sym.isScala2Macro &&
      !ddef.rhs.isEmpty &&
      !expanded(ddef.rhs).hasAttachment(TypedAhead)
    if canOpen then
      val rhsCtx = ctx.withProperty(DefDefRhsKey, Some(ddef.rhs))
      super.typedDefDef(ddef, sym)(using rhsCtx)
    else
      super.typedDefDef(ddef, sym)

  override def typedValDef(vdef: untpd.ValDef, sym: Symbol)(using Context): tpd.Tree =
    val canOpen =
      cpsClass.exists &&
      sym.is(Lazy) &&
      !sym.is(Module) &&
      !vdef.rhs.isEmpty &&
      !expanded(vdef.rhs).hasAttachment(TypedAhead)
    if canOpen then
      val rhsCtx = ctx.withProperty(DefDefRhsKey, Some(vdef.rhs))
      super.typedValDef(vdef, sym)(using rhsCtx)
    else
      super.typedValDef(vdef, sym)

  override def typedReturn(tree: untpd.Return)(using Context): tpd.Return =
    val res = super.typedReturn(tree)
    if cpsClass.exists && !isTypeOrPattern then
      val targetSym = res.from.symbol
      val active = ctx.property(ActiveFramesKey).getOrElse(Nil)
      var seenTarget = false
      var stop = false
      val it = active.iterator
      while it.hasNext && !stop do
        val f = it.next()
        if seenTarget && f.owner != targetSym then
          stop = true
        else
          f.returnPositions += ((tree.srcPos, ctx.typerState))
          if f.owner == targetSym then seenTarget = true
    res

  override def typedExpr(tree: untpd.Tree, pt: Type = WildcardType)(using Context): tpd.Tree =
    if ctx.property(DefDefRhsKey).exists(_.eq(tree)) then
      val nextCtx = ctx.withProperty(DefDefRhsKey, None)
      inNewCpsFrame(tree, pt, allowCpsResult = false)(using nextCtx)
    else if ctx.property(CaseGuardKey).exists(_.eq(tree)) then
      val nextCtx = ctx.withProperty(CaseGuardKey, None)
      val g = inNewCpsFrame(tree, defn.BooleanType, allowCpsResult = true)(using nextCtx)
      if extractCps(g.tpe).isDefined then
        report.error(
          "CPS computations are not supported inside pattern match guards (move the condition into an `if` inside the case body)",
          tree.srcPos
        )
        tpd.Literal(Constant(false)).withSpan(tree.span)
      else g
    else if ctx.property(CaseBodyKey).exists(_.eq(tree)) then
      val casePt = ctx.property(CaseValuePtKey).getOrElse(pt)
      val nextCtx = ctx.withProperty(CaseBodyKey, None).withProperty(CaseValuePtKey, None)
      inNewCpsFrame(tree, casePt, allowCpsResult = currentFrame.isDefined)(using nextCtx)
    else
      super.typedExpr(tree, pt)

  // ---------------------------------------------------------------------------
  // Core entry: typedUnadapted + typed + adapt
  // ---------------------------------------------------------------------------

  /** Keep uninstantiated CPS answer-type variables (including ones nested
   *  inside type constructors like `List[?B]`, `Option[?B]`, `?S => (?S, ?R)`)
   *  alive for the duration of the enclosing `CpsFrame` so `adapt` and
   *  `closeFrame` can unify them with sibling binds or the enclosing delimiter.
   */
  override protected def simplify(tree: tpd.Tree, pt: Type, locked: TypeVars)(using Context): tree.type =
    if cpsClass.exists && !isTypeOrPattern then
      currentFrame match
        case Some(frame) =>
          extractCps(tree.tpe).foreach { (mType, _) =>
            mType.foreachPart {
              case tv: TypeVar if !tv.isInstantiated =>
                frame.lockedAnswerVars += tv
              case _ =>
            }
          }
          if frame.lockedAnswerVars.nonEmpty then
            var locked1 = locked
            for tv <- frame.lockedAnswerVars do
              if !tv.isInstantiated then locked1 = locked1 + tv
            return super.simplify(tree, pt, locked1)
        case None =>
    super.simplify(tree, pt, locked)

  private def curSpecArg(using Context): untpd.Tree =
    ctx.property(SpecArgKey).getOrElse(untpd.EmptyTree)

  override def typedUnadapted(initTree: untpd.Tree, pt: Type, locked: TypeVars)(using Context): tpd.Tree =
    // Record ApplyWatcher start index for CBV argument lifting (both committable
    // and speculative `explore` passes) and tag outermost speculative argument.
    val watchers = ctx.property(ApplyWatchersKey).getOrElse(Nil)
    val comm = ctx.typerState.isGlobalCommittable
    var nextSpecArg: Option[untpd.Tree] = None
    if watchers.nonEmpty then
      currentFrame.foreach { f =>
        val w = watchers.head
        val idx = w.indexOfArg(initTree)
        if idx >= 0 then
          if comm && w.argStartIdx(idx) < 0 then
            w.argStartIdx(idx) = f.entries.length
          else if !comm && w.argStartIdx(idx) < 0 then
            w.argStartIdx(idx) = f.specEntries.length
          if !comm && ctx.property(SpecArgKey).isEmpty then
            nextSpecArg = Some(initTree)
      }
    val workCtx = nextSpecArg match
      case Some(sa) => ctx.withProperty(SpecArgKey, Some(sa))
      case None     => ctx
    inContext(workCtx) {
      // Delimited CPS-typed sub-expression boundary (e.g., `reset { ... }`,
      // `reify(...)`, `val c: CPS[M, A] = ...`, CPS-expecting call args).
      if cpsClass.exists
        && !isTypeOrPattern
        && !isTailTree(initTree)
        && initTree.isTerm
        && !initTree.isInstanceOf[untpd.DefTree]
        && !initTree.isInstanceOf[untpd.TypedSplice]
        && !initTree.isEmpty
        && !expanded(initTree).hasAttachment(TypedAhead)
        && extractExpectedCps(pt).isDefined
      then
        inNewCpsFrame(initTree, pt)
      else
        val res =
          if cpsClass.exists && !isTypeOrPattern && !expanded(initTree).hasAttachment(TypedAhead) then
            initTree match
              case tr: untpd.Try =>
                typedCpsTry(tr, pt)
              case ptr: untpd.ParsedTry =>
                typedCpsParsedTry(ptr, pt)
              case _ =>
                super.typedUnadapted(initTree, pt, locked)
          else
            super.typedUnadapted(initTree, pt, locked)
        // Unwrap non-tail CPS values before returning from `typedUnadapted` so
        // `FunProto.typedArg`'s cache (`state.typedArg`) records the unwrapped
        // value type `A` rather than polluting polymorphic type params with `CPS[M, A]`.
        if cpsClass.exists
          && !isTypeOrPattern
          && !isTailTree(initTree)
          && !initTree.isInstanceOf[untpd.DefTree]
          && !initTree.isInstanceOf[untpd.TypedSplice]
          && res.isTerm
          && !res.isInstanceOf[tpd.DefTree]
          && !res.tpe.isError
          && !res.tpe.widen.isInstanceOf[MethodOrPoly]
        then
          currentFrame match
            case Some(frame) =>
              extractCps(res.tpe) match
                case Some((mType, aType)) if shouldUnwrapNonTail(res, pt, frame) =>
                  unwrapNonTail(res, mType, aType, frame)
                case _ => res
            case None => res
        else res
    }

  override def typed(tree: untpd.Tree, pt: Type, locked: TypeVars)(using Context): tpd.Tree =
    val isTail = isTailTree(tree)
    if isTail then
      // Clear InTailAdapt while typing sub-expressions; only this node's own
      // adapt sees InTailAdapt = true. Keep TailTreeKey so typedUnadapted knows
      // this exact tree is already the tail of the current CpsFrame.
      val innerCtx = ctx.withProperty(InTailAdaptKey, None)
      if ctx.phase.isTyper then Typer.assertPositioned(tree)
      if tree.source != ctx.source && tree.source.exists then
        typed(tree, pt, locked)(using ctx.withSource(tree.source))
      else if ctx.run.nn.isCancelled then
        tree.withType(WildcardType)
      else
        val isLeafTailWithExpectedCps =
          !tree.isInstanceOf[untpd.Block | untpd.If | untpd.Match | untpd.Try | untpd.ParsedTry | untpd.Parens] &&
          extractExpectedCps(pt).isDefined &&
          !isUncpsAnnotated(pt)
        if isLeafTailWithExpectedCps then
          val (_, aExp) = extractExpectedCps(pt).get
          Typer.tryEither {
            val unadapted = typedUnadapted(tree, pt, locked)(using ctx.withProperty(InTailAdaptKey, None))
            adapt(unadapted, pt, locked)(using ctx.withProperty(InTailAdaptKey, Some(java.lang.Boolean.TRUE)))
          } { (_, _) =>
            val unadapted = typedUnadapted(tree, aExp, locked)(using ctx.withProperty(InTailAdaptKey, None))
            adapt(unadapted, aExp, locked)(using ctx.withProperty(InTailAdaptKey, Some(java.lang.Boolean.TRUE)))
          }
        else
          val unadapted = typedUnadapted(tree, pt, locked)(using innerCtx)
          adapt(unadapted, pt, locked)(using ctx.withProperty(InTailAdaptKey, Some(java.lang.Boolean.TRUE)))
    else
      super.typed(tree, pt, locked)(using ctx.withProperty(InTailAdaptKey, None))

  /** 1. Peel expected `CPS[M, A]` for lambda literals in tail position so
   *     direct-style function tails like `def f(): CPS[Int, Int => Int] = { val n = bing(10); x => x + n }`
   *     infer parameter types from `A`.
   *  2. Inside `shift(k => body)`, allow the unannotated continuation parameter
   *     `k` to receive the formal type `?A => ?M` even while `?A` or `?M` are
   *     still uninstantiated `TypeVar`s, so calls `k(arg)` inside `body` can
   *     infer `?A` (and `?M`) directly without explicit `shift[M, A]` type args.
   */
  override def typedFunctionValue(tree: untpd.Function, pt: Type)(using Context): tpd.Tree =
    extractExpectedCps(pt) match
      case Some((_, aExp)) if !isUncpsAnnotated(pt) =>
        return super.typedFunctionValue(tree, aExp)
      case _ =>

    val inShiftArg = ctx.property(InShiftArgKey).exists(_.booleanValue())
    if inShiftArg && cpsClass.exists then
      val clearCtx = ctx.withProperty(InShiftArgKey, None)
      tree.args match
        case List(param: untpd.ValDef) if param.tpt.isEmpty =>
          pt.dealias match
            case defn.FunctionOf(List(formal), _, false)
              if defn.isFunctionNType(formal) && !isFullyDefined(formal, ForceDegree.none) =>
              val paramTpt = untpd.TypedSplice(
                tpd.TypeTree(formal, inferred = true).withSpan(param.span.endPos)
              )
              val param1 = untpd.cpy.ValDef(param)(tpt = paramTpt)
              val tree1 = untpd.cpy.Function(tree)(List(param1), tree.body).asInstanceOf[untpd.Function]
              return super.typedFunctionValue(tree1, pt)(using clearCtx)
            case _ =>
        case _ =>
      super.typedFunctionValue(tree, pt)(using clearCtx)
    else
      super.typedFunctionValue(tree, pt)

  override def adapt(tree: tpd.Tree, pt: Type, locked: TypeVars)(using Context): tpd.Tree =
    if !cpsClass.exists
      || isTypeOrPattern
      || tree.tpe.isError
      || !tree.isTerm
      || tree.isInstanceOf[tpd.DefTree]
    then
      return super.adapt(tree, pt, locked)

    val isTail = inTailAdapt

    // Case 1: Tail expression under expected CPS[M, A]
    if isTail then
      extractExpectedCps(pt) match
        case Some((mExp, aExp)) if !isUncpsAnnotated(pt) =>
          extractCpsOrLowerBound(tree.tpe) match
            case Some((mAct, _)) =>
              val lifted =
                if isStrictSuffix(mAct, mExp) then liftTo(tree, mExp)
                else tree
              return super.adapt(lifted, pt, locked)
            case None =>
              // Keep polymorphic 0-arg CPS references (e.g. `get[S, R]: CPS[...]`)
              // AND implicit-param CPS calls (e.g. `reset(body)(using Resettable)`)
              // adapted against `pt` (not `aExp`) so Dotty instantiates type params
              // and synthesizes `using` args directly against `CPS[M, A]`.
              tree.tpe.widen.dealias match
                case mp: MethodOrPoly
                  if (mp.isInstanceOf[PolyType] || mp.isImplicitMethod)
                    && extractCpsOrLowerBound(mp.finalResultType).isDefined =>
                  return super.adapt(tree, pt, locked)
                case _ =>
                  // Direct-style value in tail position of a CPS-expecting frame:
                  // adapt against `aExp` and let `closeFrame` wrap in `shiftUnit`.
                  return super.adapt(tree, aExp, locked)
        case _ =>
          // Tail expression with non-CPS or Wildcard expected type:
          // in a nested control-flow branch frame (`if`/`match`), a CPS[M, A]
          // branch is allowed under a non-CPS expected type `pt` whenever `A <:< pt`
          // (the enclosing `if`/`match` will then unwrap into the outer frame).
          if currentFrame.exists(_.allowCpsResult) then
            extractCps(tree.tpe) match
              case Some((_, aAct)) if !pt.isValueType || (aAct.widen <:< pt) =>
                return tree
              case _ =>
          // Never let Scala's implicit Unit value-discarding silently swallow a
          // tail `CPS[M, A]` computation (e.g. tail `shift`, `while`, `if`, `try`
          // in a `Unit`-returning def/lambda). Return it unadapted so `inNewCpsFrame`
          // reports an unhandled CPS computation error.
          if pt.isValueType
            && pt.widen.isRef(defn.UnitClass)
            && extractCps(tree.tpe).isDefined
            && !isUncpsAnnotated(tree.tpe)
          then
            return tree
          return super.adapt(tree, pt, locked)

    // Case 2: Non-tail expression inside an active CpsFrame
    currentFrame match
      case Some(frame) =>
        extractCps(tree.tpe) match
          case Some((mType, aType)) if shouldUnwrapNonTail(tree, pt, frame) =>
            val refTree = unwrapNonTail(tree, mType, aType, frame)
            super.adapt(refTree, pt, locked)
          case _ =>
            super.adapt(tree, pt, locked)
      case None =>
        super.adapt(tree, pt, locked)

  /** Unwrap a non-tail `tree: CPS[mType, aType]` into a `Bind` in `frame`.
   *  If `mType` still contains uninstantiated `TypeVar`s and the enclosing
   *  frame has a concrete answer-type hint, speculatively unify `mType` with
   *  the hint so `aType` resolves immediately (e.g. `getS`, `choose`, `reflectOpt`).
   */
  private def unwrapNonTail(
      tree: tpd.Tree,
      mType: Type,
      aType: Type,
      frame: CpsFrame
  )(using Context): tpd.Tree =
    var mCur = mType.dealias
    if !isFullyDefined(mCur, ForceDegree.none) then
      val mHint = answerTypeHint(frame)
      if mHint.ne(WildcardType) then
        // Attempt unification with `mHint` (or its suffixes) without emitting
        // errors on mismatch (real mismatches are still caught at `closeFrame`).
        def tryUnifyWithSuffixes(target: Type): Boolean =
          val d = target.dealias
          if TypeComparer.isSameType(mCur, d) then true
          else
            extractCps(d) match
              case Some((mOuter, _)) => tryUnifyWithSuffixes(mOuter)
              case None              => false
        tryUnifyWithSuffixes(mHint)
        mCur = mType.dealias

    val aWiden = aType.dealias.widen
    val sym = newSymbol(
      frame.owner,
      frame.freshBindName(),
      Synthetic | Local,
      aWiden,
      NoSymbol,
      tree.span
    )
    val ownedCps =
      if ctx.owner != frame.owner then tree.changeNonLocalOwners(frame.owner)
      else tree
    val bindEntry = FrameEntry.Bind(sym, ownedCps, mCur, aWiden, ctx.typerState)
    if ctx.typerState.isGlobalCommittable then
      frame.entries += bindEntry
      frame.bindSyms += sym
    else
      frame.specEntries += SpecEntry(bindEntry, curSpecArg)
      frame.specBindSyms += sym
    tpd.ref(sym).withSpan(tree.span)

  /** True if a non-tail `tree: CPS[M, A]` should unwrap into the enclosing frame. */
  private def shouldUnwrapNonTail(tree: tpd.Tree, pt: Type, frame: CpsFrame)(using Context): Boolean =
    tree match
      case id: tpd.Ident if frame.bindSyms.contains(id.symbol) || frame.specBindSyms.contains(id.symbol) =>
        return false
      case _ =>
    if isUncpsAnnotated(tree.tpe) || isUncpsAnnotated(pt) then false
    else if extractExpectedCps(pt).isDefined then false
    else
      pt.revealIgnored match
        case sel: SelectionProto =>
          // Keep CPS extension methods (`c.run`, `c.flatMap`, `c.map`, `c.isTrivial`,
          // `c.getTrivial`) on CPS itself; unwrap everything else (`==`, `!=`, `toString`, `+`, ...).
          !cpsModule.info.decl(sel.name).alternatives.exists(_.symbol.is(Extension))
        case _ =>
          true

  // ---------------------------------------------------------------------------
  // Blocks: interleave statements with Binds in exact source order
  // ---------------------------------------------------------------------------

  override def typedBlock(tree: untpd.Block, pt: Type)(using Context): tpd.Tree =
    val frameOpt = currentFrame
    if frameOpt.isEmpty
      || !cpsClass.exists
      || ctx.mode.is(Mode.Pattern)
      || tree.expr.isInstanceOf[untpd.Closure]
    then
      return super.typedBlock(tree, pt)

    val frame = frameOpt.get
    val isBlockTail = isTailTree(tree)
    val comm = ctx.typerState.isGlobalCommittable
    val specArg = curSpecArg
    val entryMark = frame.bufLength(comm)
    val blockTs = ctx.typerState
    val origCtx = ctx

    val stats0 = tree.stats
    index(stats0)

    val statsBuf = new mutable.ListBuffer[tpd.Tree]
    var enumContexts: SimpleIdentityMap[Symbol, Context] = SimpleIdentityMap.empty
    val initialNotNullInfos = ctx.notNullInfos

    @tailrec def traverse(stats: List[untpd.Tree])(using Context): Context = stats match
      case (imp: untpd.Import) :: rest =>
        val imp1 = typed(imp)(using withoutTailTree)
        statsBuf += imp1
        frame.pushEntry(FrameEntry.Stat(imp1, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
        traverse(rest)(using ctx.importContext(imp, imp1.symbol))

      case (mdef: untpd.DefTree) :: rest =>
        mdef.removeAttachment(ExpandedTree) match
          case Some(xtree) =>
            traverse(xtree :: rest)
          case None =>
            val newCtx =
              val c0 =
                if ctx.owner.isTerm && adaptCreationContext(mdef) then ctx
                else ctx.withNotNullInfos(initialNotNullInfos)
              withoutTailTree(using c0)
            typed(mdef)(using newCtx) match
              case mdef1: tpd.DefDef
                if mdef1.symbol.is(Inline, butNot = Deferred)
                  && !dotty.tools.dotc.inlines.Inlines.bodyToInline(mdef1.symbol).isEmpty =>
                val expandedDefs = inlineExpansion(mdef1)
                statsBuf ++= expandedDefs
                expandedDefs.foreach(d =>
                  frame.pushEntry(FrameEntry.Stat(d, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
                )
              case mdef1: tpd.TypeDef if mdef1.symbol.is(Enum, butNot = Case) =>
                enumContexts = enumContexts.updated(mdef1.symbol, ctx)
                statsBuf += mdef1
                frame.pushEntry(FrameEntry.Stat(mdef1, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
              case tpd.EmptyTree =>
                ()
              case mdef1 =>
                statsBuf += mdef1
                frame.pushEntry(FrameEntry.Stat(mdef1, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
            traverse(rest)

      case Trees.Thicket(subStats) :: rest =>
        traverse(subStats ::: rest)

      case (stat: untpd.Export) :: rest =>
        val stat1 = typed(stat)(using withoutTailTree)
        val fwds = stat.attachmentOrElse(ExportForwarders, Nil)
        statsBuf += stat1
        statsBuf ++= fwds
        frame.pushEntry(FrameEntry.Stat(stat1, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
        fwds.foreach(f =>
          frame.pushEntry(FrameEntry.Stat(f, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
        )
        traverse(rest)

      case (stat: untpd.ExtMethods) :: rest =>
        val xtree = stat.removeAttachment(ExpandedTree).get
        traverse(xtree :: rest)

      case stat :: rest =>
        val statCtx = withoutTailTree(using ctx.exprContext(stat, ctx.owner))
        val stat1 = typed(stat)(using statCtx)
        // Drop pure synthetic references left behind by bare CPS statements like `bing(40)`
        val isSyntheticCpsRef = stat1 match
          case id: tpd.Ident => frame.bindSyms.contains(id.symbol) || frame.specBindSyms.contains(id.symbol)
          case _             => false
        if !isSyntheticCpsRef then
          Linter.warnOnInterestingResultInStatement(stat1)
          statsBuf += stat1
          frame.pushEntry(FrameEntry.Stat(stat1, ctx.typerState), ctx.typerState.isGlobalCommittable, curSpecArg)
        traverse(rest)(using stat1.nullableContext)

      case Nil =>
        ctx

    def finalizeStat(stat: tpd.Tree)(using Context): tpd.Tree = stat match
      case stat: tpd.TypeDef if stat.symbol.is(Module) =>
        val enumContext = enumContexts(stat.symbol.linkedClass)
        if enumContext != null then
          checkEnumCaseRefsLegal(stat, enumContext)
        stat.removeAttachment(AttachedDeriver) match
          case Some(deriver) => deriver.finalize(stat)
          case None          => stat
      case _ =>
        stat

    val exprCtx0 = traverse(stats0)
    val stats1 = statsBuf.toList.mapConserve(finalizeStat)
    checkNoTargetNameConflict(stats1)

    val exprCtx =
      if isBlockTail then withTailTree(tree.expr)(using exprCtx0)
      else withoutTailTree(using exprCtx0)

    var expr1 = typedExpr(tree.expr, pt.dropIfProto)(using exprCtx)

    inContext(origCtx) {
      if ctx.mode.is(Mode.SafeNulls)
        && !exprCtx.mode.is(Mode.SafeNulls)
        && pt.isValueType
        && !inContext(exprCtx.addMode(Mode.SafeNulls))(expr1.tpe <:< pt)
      then
        expr1 = expr1.cast(pt)

      val hasBinds =
        frame.activeBindCountSince(entryMark, blockTs, comm) > 0

      val avoidPt =
        if extractCps(expr1.tpe).isEmpty then
          extractExpectedCps(pt).map(_._2).getOrElse(pt)
        else pt

      if !hasBinds then
        // Pure block: remove any statements pushed to frame and return standard Block
        frame.truncateTo(entryMark, comm)
        ensureNoLocalRefs(
          untpd.cpy.Block(tree)(stats1, expr1)
            .withType(expr1.tpe)
            .withNotNullInfo(stats1.foldRight(expr1.notNullInfo)(_.notNullInfo.seq(_))),
          avoidPt,
          tpd.localSyms(stats1)
        )
      else
        // Statements and Binds are already interleaved in `frame.entries` in exact order.
        // Avoid leaking local singleton types out of the block (using `avoidPt` so
        // `ensureNoLocalRefs` never casts a direct-style local ref to `CPS[M, A]`).
        ensureNoLocalRefs(expr1, avoidPt, tpd.localSyms(stats1))
    }

  // ---------------------------------------------------------------------------
  // Control flow: If and Match with isolated child CpsFrames per branch
  // ---------------------------------------------------------------------------

  override def typedIf(tree: untpd.If, pt: Type)(using Context): tpd.Tree =
    if !cpsClass.exists || tree.isInline || isTypeOrPattern then
      return super.typedIf(tree, pt)

    val cond1 = typed(tree.cond, defn.BooleanType)(using withoutTailTree)

    def isIncomplete(t: untpd.If): Boolean = t.elsep match
      case untpd.EmptyTree => true
      case elsep: untpd.If => isIncomplete(elsep)
      case _               => false

    def gadtAdaptBranch(t: tpd.Tree, branchPt: Type): tpd.Tree =
      TypeComparer.testSubType(t.tpe.widenExpr, branchPt) match
        case CompareResult.OKwithGADTUsed =>
          t.cast(branchPt)
        case _ => t

    val result =
      if tree.elsep.isEmpty then
        val thenp0 = inNewCpsFrame(tree.thenp, WildcardType, allowCpsResult = currentFrame.isDefined)(using cond1.nullableContextIf(true))
        extractCps(thenp0.tpe) match
          case Some((mThen, aThen)) =>
            val unitLit = tpd.unitLiteral.withSpan(tree.span.endPos)
            val thenp1 =
              if aThen.widen.isRef(defn.UnitClass) then thenp0
              else
                val dummySym = newSymbol(ctx.owner, termName("cpsUnit$"), Synthetic | Local, aThen.widen, NoSymbol, thenp0.span).asTerm
                makeFlatMap(thenp0, dummySym, aThen.widen, makeShiftUnit(mThen, unitLit), mThen, ctx.owner)
            val elsep1 = makeShiftUnit(mThen, unitLit)
            untpd.cpy.If(tree)(cond1, thenp1, elsep1).withType(cpsApplied(mThen, defn.UnitType))
          case None =>
            val thenp1 = adapt(thenp0, defn.UnitType)
            val elsep1 = tpd.unitLiteral.withSpan(tree.span.endPos)
            untpd.cpy.If(tree)(cond1, thenp1, elsep1).withType(defn.UnitType)
      else
        val branchPt = if isIncomplete(tree) then defn.UnitType else pt.dropIfProto
        val allowCps = currentFrame.isDefined
        val thenp0 = inNewCpsFrame(tree.thenp, branchPt, allowCpsResult = allowCps)(using cond1.nullableContextIf(true))
        val elsep0 = inNewCpsFrame(tree.elsep, branchPt, allowCpsResult = allowCps)(using cond1.nullableContextIf(false))

        val (thenp1, elsep1): (tpd.Tree, tpd.Tree) = (extractCps(thenp0.tpe), extractCps(elsep0.tpe)) match
          case (None, None) =>
            val harmonized: List[tpd.Tree] = harmonic(harmonize, pt)(List(thenp0, elsep0))
            (harmonized.head, harmonized.tail.head)
          case (Some((m1, _)), Some((m2, _))) =>
            val mJoin = suffixJoin(m1, m2, tree.srcPos)
            (liftTo(thenp0, mJoin), liftTo(elsep0, mJoin))
          case (Some((m1, _)), None) =>
            (thenp0, makeShiftUnit(m1, elsep0))
          case (None, Some((m2, _))) =>
            (makeShiftUnit(m2, thenp0), elsep0)

        val resType = (extractCps(thenp1.tpe), extractCps(elsep1.tpe)) match
          case (Some((m1, a1)), Some((_, a2))) =>
            cpsApplied(m1, a1 | a2)
          case _ =>
            thenp1.tpe | elsep1.tpe
        val thenp2 = gadtAdaptBranch(thenp1, resType)
        val elsep2 = gadtAdaptBranch(elsep1, resType)
        untpd.cpy.If(tree)(cond1, thenp2, elsep2).withType(resType)

    def thenPathInfo = cond1.notNullInfoIf(true).seq(result.thenp.notNullInfo)
    def elsePathInfo = cond1.notNullInfoIf(false).seq(result.elsep.notNullInfo)
    result.withNotNullInfo(
      if result.thenp.tpe.isRef(defn.NothingClass) then elsePathInfo
      else if result.elsep.tpe.isRef(defn.NothingClass) then thenPathInfo
      else thenPathInfo.alt(elsePathInfo)
    )

  override def typedCase(
      tree: untpd.CaseDef,
      sel: tpd.Tree,
      wideSelType: Type,
      pt: Type
  )(using Context): tpd.CaseDef =
    if !cpsClass.exists || isTypeOrPattern then
      return super.typedCase(tree, sel, wideSelType, pt)
    // Intercept `tree.guard` (rejecting CPS in pattern guards) and `tree.body`
    // inside `super.typedCase` so each case body runs in its own isolated CpsFrame
    // while keeping all GADT, pattern-indexing, and nullability logic from `Typer.typedCase`.
    val caseCtx0 = ctx.withProperty(CaseBodyKey, Some(tree.body))
    val caseCtx =
      if tree.guard.isEmpty then caseCtx0
      else caseCtx0.withProperty(CaseGuardKey, Some(tree.guard))
    super.typedCase(tree, sel, wideSelType, pt)(using caseCtx)

  override def typedMatchFinish(
      tree: untpd.Match,
      sel: tpd.Tree,
      wideSelType: Type,
      cases: List[untpd.CaseDef],
      pt: Type
  )(using Context): tpd.Tree =
    if !cpsClass.exists || isTypeOrPattern then
      return super.typedMatchFinish(tree, sel, wideSelType, cases, pt)

    // When `pt` is a non-CPS value type inside an active CpsFrame, pass
    // `WildcardType` to `typedCases` (stashing `pt` in `CaseValuePtKey`) so
    // `Typer.typedCase`'s GADT `ensureConforms(pt1)` never silently casts a
    // `CPS[M, A]` branch via `.asInstanceOf[pt]`.
    val droppedPt = pt.dropIfProto
    val deferPt = currentFrame.isDefined && droppedPt.isValueType && extractExpectedCps(droppedPt).isEmpty
    val rawCases: List[tpd.CaseDef] =
      if deferPt then
        typedCases(cases, sel, wideSelType, WildcardType)(using ctx.withProperty(CaseValuePtKey, Some(droppedPt)))
      else
        typedCases(cases, sel, wideSelType, droppedPt)
    val cpsInfos: List[Option[(Type, Type)]] = rawCases.map(c => extractCps(c.body.tpe))

    val cases1: List[tpd.CaseDef] =
      if cpsInfos.forall(_.isEmpty) then
        val adapted =
          if deferPt then
            rawCases.map { c =>
              if c.body.tpe.widenExpr <:< droppedPt then c
              else tpd.cpy.CaseDef(c)(body = c.body.ensureConforms(droppedPt))
            }
          else rawCases
        harmonic(harmonize, pt)(adapted).asInstanceOf[List[tpd.CaseDef]]
      else
        val ms = cpsInfos.collect { case Some((m, _)) => m }
        val mJoin = ms.tail.foldLeft(ms.head)((acc, m) => suffixJoin(acc, m, tree.srcPos))
        rawCases.zip(cpsInfos).map {
          case (c, Some(_)) =>
            val body1 = liftTo(c.body, mJoin)
            tpd.cpy.CaseDef(c)(body = body1)
          case (c, None) =>
            val body1 = makeShiftUnit(mJoin, c.body)
            tpd.cpy.CaseDef(c)(body = body1)
        }

    var nni = sel.notNullInfo
    if cases1.nonEmpty then nni = nni.seq(cases1.map(_.notNullInfo).reduce(_.alt(_)))
    val matchTree0 = assignType(untpd.cpy.Match(tree)(sel, cases1), sel, cases1).withNotNullInfo(nni)
    if cpsInfos.exists(_.isDefined) && cases1.nonEmpty then
      val caseCps = cases1.map(c => extractCps(c.body.tpe))
      if caseCps.forall(_.isDefined) then
        val mRes = caseCps.head.get._1
        val aRes = caseCps.map(_.get._2).reduce(_ | _)
        matchTree0.withType(cpsApplied(mRes, aRes))
      else matchTree0
    else matchTree0

  // ---------------------------------------------------------------------------
  // Control flow: `while` loops (Deprecating Observers Appendix A fast path)
  //               and `try` / `catch` / `finally`
  // ---------------------------------------------------------------------------

  /** Build a 0-argument thunk `() => body` owned by `ctx.owner`. */
  private def makeThunk(body: tpd.Tree, resType: Type, span: Span)(using Context): tpd.Tree =
    val mt = MethodType(Nil, Nil, resType)
    val meth = newAnonFun(ctx.owner, mt, coord = span)
    tpd.Closure(meth, _ => body.changeNonLocalOwners(meth)).withSpan(span)

  /** Map a `CPS[M, A]` expression to `CPS[M, Unit]` via `.map(_ => ())`,
   *  preserving `isTrivial == true` on the fast path.
   */
  private def mapCpsToUnit(cpsTree: tpd.Tree, mType: Type, aType: Type)(using Context): tpd.Tree =
    if aType.widen.isRef(defn.UnitClass) then cpsTree
    else
      val mod = cpsModule
      val mapSym = mod.info.member(termName("mapCps")).symbol
      val aWiden = aType.widen
      val mt = MethodType(List(termName("cpsUnit$")), List(aWiden), defn.UnitType)
      val meth = newAnonFun(ctx.owner, mt, coord = cpsTree.span)
      val fn = tpd.Closure(meth, _ => tpd.unitLiteral.withSpan(cpsTree.span)).withSpan(cpsTree.span)
      val mTpt = tpd.TypeTree(mType, inferred = true).withSpan(cpsTree.span)
      val aTpt = tpd.TypeTree(aWiden, inferred = true).withSpan(cpsTree.span)
      val uTpt = tpd.TypeTree(defn.UnitType, inferred = true).withSpan(cpsTree.span)
      val sel = cpsModuleRef(cpsTree.span).select(mapSym).withSpan(cpsTree.span)
      tpd.TypeApply(sel, List(mTpt, aTpt, uTpt)).withSpan(cpsTree.span)
        .appliedToArgs(List(cpsTree, fn)).withSpan(cpsTree.span)

  override def typedWhileDo(tree: untpd.WhileDo)(using Context): tpd.Tree =
    if !cpsClass.exists || isTypeOrPattern then
      return super.typedWhileDo(tree)

    inContext(whileContext(tree.span)) {
      val cond0 =
        if tree.cond.eq(untpd.EmptyTree) then tpd.EmptyTree
        else inNewCpsFrame(tree.cond, defn.BooleanType, allowCpsResult = true)
      val condCpsOpt =
        if cond0.isEmpty then None
        else extractCps(cond0.tpe)
      val bodyCtx =
        if condCpsOpt.isEmpty && !cond0.isEmpty then cond0.nullableContextIf(true)
        else ctx
      val body0 = inNewCpsFrame(tree.body, WildcardType, allowCpsResult = true)(using bodyCtx)
      val bodyCpsOpt = extractCps(body0.tpe)

      (condCpsOpt, bodyCpsOpt) match
        case (None, None) =>
          val body1 = adapt(body0, defn.UnitType)(using bodyCtx)
          assignType(untpd.cpy.WhileDo(tree)(cond0, body1))
            .withNotNullInfo(body1.notNullInfo.retractedInfo.seq(cond0.notNullInfoIf(false)))

        case (None, Some((mBody, aBody))) =>
          val bodyUnit = mapCpsToUnit(body0, mBody, aBody)
          val condExpr =
            if cond0.isEmpty then tpd.Literal(Constant(true)).withSpan(tree.span)
            else cond0
          val condThunk = makeThunk(condExpr, defn.BooleanType, condExpr.span)
          val bodyThunk = makeThunk(bodyUnit, cpsApplied(mBody, defn.UnitType), bodyUnit.span)
          val mod = cpsModule
          val sym = mod.info.member(termName("whileLoopPureCond")).symbol
          val mTpt = tpd.TypeTree(mBody, inferred = true).withSpan(tree.span)
          tpd.TypeApply(cpsModuleRef(tree.span).select(sym).withSpan(tree.span), List(mTpt))
            .withSpan(tree.span)
            .appliedToArgs(List(condThunk, bodyThunk))
            .withSpan(tree.span)

        case (Some((mCond, _)), None) =>
          val body1 = adapt(body0, defn.UnitType)(using bodyCtx)
          val condThunk = makeThunk(cond0, cpsApplied(mCond, defn.BooleanType), cond0.span)
          val bodyThunk = makeThunk(body1, defn.UnitType, body1.span)
          val mod = cpsModule
          val sym = mod.info.member(termName("whileLoopPureBody")).symbol
          val mTpt = tpd.TypeTree(mCond, inferred = true).withSpan(tree.span)
          tpd.TypeApply(cpsModuleRef(tree.span).select(sym).withSpan(tree.span), List(mTpt))
            .withSpan(tree.span)
            .appliedToArgs(List(condThunk, bodyThunk))
            .withSpan(tree.span)

        case (Some((mCond, _)), Some((mBody, aBody))) =>
          val mJoin = suffixJoin(mCond, mBody, tree.srcPos)
          val condLifted = liftTo(cond0, mJoin)
          val bodyLifted = liftTo(mapCpsToUnit(body0, mBody, aBody), mJoin)
          val condThunk = makeThunk(condLifted, cpsApplied(mJoin, defn.BooleanType), condLifted.span)
          val bodyThunk = makeThunk(bodyLifted, cpsApplied(mJoin, defn.UnitType), bodyLifted.span)
          val mod = cpsModule
          val sym = mod.info.member(termName("whileLoop")).symbol
          val mTpt = tpd.TypeTree(mJoin, inferred = true).withSpan(tree.span)
          tpd.TypeApply(cpsModuleRef(tree.span).select(sym).withSpan(tree.span), List(mTpt))
            .withSpan(tree.span)
            .appliedToArgs(List(condThunk, bodyThunk))
            .withSpan(tree.span)
    }

  private def typedCpsParsedTry(tree: untpd.ParsedTry, pt: Type)(using Context): tpd.Tree =
    val cases: List[untpd.CaseDef] = tree.handler match
      case untpd.Match(untpd.EmptyTree, cs) => cs
      case untpd.EmptyTree                  => Nil
      case handler =>
        val handler1 = typed(handler, defn.FunctionType(1).appliedTo(defn.ThrowableType, pt))
        dotty.tools.dotc.ast.desugar.makeTryCase(handler1) :: Nil
    typedCpsTry(untpd.Try(tree.expr, cases, tree.finalizer).withSpan(tree.span), pt)

  private def typedCpsTry(tree: untpd.Try, pt: Type)(using Context): tpd.Tree =
    val droppedPt = pt.dropIfProto
    val allowCps = currentFrame.isDefined || extractExpectedCps(droppedPt).isDefined
    val deferPt = currentFrame.isDefined && droppedPt.isValueType && extractExpectedCps(droppedPt).isEmpty

    // Preserve saferExceptions `CanThrow` capability plumbing from `Typer.typedTry`
    val casesEmptyBody1 = tree.cases.mapconserve(untpd.cpy.CaseDef(_)(body = untpd.EmptyTree))
    val casesEmptyBody2 = typedCases(casesEmptyBody1, tpd.EmptyTree, defn.ThrowableType, WildcardType)
    val exprWithCaps = addCanThrowCapabilities(tree.expr, casesEmptyBody2)

    val expr0 = inNewCpsFrame(exprWithCaps, droppedPt, allowCpsResult = allowCps)
    val casesCtx = ctx.addNotNullInfo(expr0.notNullInfo.retractedInfo)
    val cases0: List[tpd.CaseDef] =
      if deferPt then
        typedCases(tree.cases, tpd.EmptyTree, defn.ThrowableType, WildcardType)(
          using casesCtx.withProperty(CaseValuePtKey, Some(droppedPt))
        )
      else
        typedCases(tree.cases, tpd.EmptyTree, defn.ThrowableType, droppedPt)(using casesCtx)

    var nni = expr0.notNullInfo.retractedInfo
    if cases0.nonEmpty then nni = nni.seq(cases0.map(_.notNullInfo.retractedInfo).reduce(_.alt(_)))

    val fin0 =
      if tree.finalizer.isEmpty then tpd.EmptyTree
      else inNewCpsFrame(tree.finalizer, WildcardType, allowCpsResult = true)(using ctx.addNotNullInfo(nni))

    val exprCpsOpt = extractCps(expr0.tpe)
    val caseCpsOpts = cases0.map(c => extractCps(c.body.tpe))
    val finCpsOpt = if fin0.isEmpty then None else extractCps(fin0.tpe)

    val anyCps = exprCpsOpt.isDefined || caseCpsOpts.exists(_.isDefined) || finCpsOpt.isDefined
    if !anyCps then
      // Completely pure try/catch/finally: return standard `tpd.Try`
      val allExprs =
        val adaptedCases =
          if deferPt then
            cases0.map { c =>
              if c.body.tpe.widenExpr <:< droppedPt then c
              else tpd.cpy.CaseDef(c)(body = c.body.ensureConforms(droppedPt))
            }
          else cases0
        harmonic(harmonize, pt)(expr0 :: adaptedCases)
      val expr2 = allExprs.head
      val cases2 = allExprs.tail.asInstanceOf[List[tpd.CaseDef]]
      val fin1 =
        if fin0.isEmpty then tpd.EmptyTree
        else adapt(fin0, defn.UnitType)(using ctx.addNotNullInfo(nni))
      val nni2 = nni.seq(fin1.notNullInfo)
      return assignType(untpd.cpy.Try(tree)(expr2, cases2, fin1), expr2, cases2).withNotNullInfo(nni2)

    // At least one of expr / cases / finalizer is CPS: join answer types
    val allMs = new mutable.ListBuffer[Type]
    exprCpsOpt.foreach(p => allMs += p._1)
    caseCpsOpts.foreach(_.foreach(p => allMs += p._1))
    finCpsOpt.foreach(p => allMs += p._1)
    var mJoin = allMs.head
    for m <- allMs.tail do
      mJoin = suffixJoin(mJoin, m, tree.srcPos)

    // Lift expr and case bodies to `CPS[mJoin, _]`
    val exprLifted = exprCpsOpt match
      case Some(_) => liftTo(expr0, mJoin)
      case None    => makeShiftUnit(mJoin, expr0)

    val casesLifted = cases0.zip(caseCpsOpts).map {
      case (c, Some(_)) => tpd.cpy.CaseDef(c)(body = liftTo(c.body, mJoin))
      case (c, None)    => tpd.cpy.CaseDef(c)(body = makeShiftUnit(mJoin, c.body))
    }

    val aExpr = extractCps(exprLifted.tpe).map(_._2.widen).getOrElse(expr0.tpe.widen)
    val aJoin = casesLifted.foldLeft(aExpr) { (acc, c) =>
      val ac = extractCps(c.body.tpe).map(_._2.widen).getOrElse(c.body.tpe.widen)
      (acc | ac).widen
    }
    val resCpsType = cpsApplied(mJoin, aJoin)
    val mod = cpsModule

    val coreCps: tpd.Tree =
      if casesLifted.isEmpty then exprLifted
      else
        val bodyThunk = makeThunk(exprLifted, resCpsType, exprLifted.span)
        val handlerMt = MethodType(List(termName("cpsEx$")), List(defn.ThrowableType), resCpsType)
        val handlerMeth = newAnonFun(ctx.owner, handlerMt, coord = tree.span)
        val handlerFn = tpd.Closure(handlerMeth, tss => {
          val exRef = tss.head.head
          def isCatchAll(c: tpd.CaseDef): Boolean = c.guard.isEmpty && (c.pat match
            case id: tpd.Ident if id.name == nme.WILDCARD => true
            case b: tpd.Bind => b.body match
              case id: tpd.Ident if id.name == nme.WILDCARD => true
              case t: tpd.Typed if t.tpt.tpe.widen.isRef(defn.ThrowableClass) => true
              case _ => false
            case t: tpd.Typed if t.tpt.tpe.widen.isRef(defn.ThrowableClass) => true
            case _ => false
          )
          val allCases =
            if casesLifted.exists(isCatchAll) then casesLifted
            else
              val fallbackCase = tpd.CaseDef(
                tpd.Underscore(defn.ThrowableType).withSpan(tree.span),
                tpd.EmptyTree,
                tpd.Throw(exRef).withSpan(tree.span)
              ).withSpan(tree.span)
              casesLifted :+ fallbackCase
          val matchTree = tpd.Match(exRef, allCases).withSpan(tree.span)
          matchTree.changeNonLocalOwners(handlerMeth)
        }).withSpan(tree.span)
        val tcSym = mod.info.member(termName("tryCatch")).symbol
        val mTpt = tpd.TypeTree(mJoin, inferred = true).withSpan(tree.span)
        val aTpt = tpd.TypeTree(aJoin, inferred = true).withSpan(tree.span)
        tpd.TypeApply(cpsModuleRef(tree.span).select(tcSym).withSpan(tree.span), List(mTpt, aTpt))
          .withSpan(tree.span)
          .appliedToArgs(List(bodyThunk, handlerFn))
          .withSpan(tree.span)

    if fin0.isEmpty then coreCps
    else
      val finCps = finCpsOpt match
        case Some((mFin, aFin)) => liftTo(mapCpsToUnit(fin0, mFin, aFin), mJoin)
        case None               => makeShiftUnit(mJoin, adapt(fin0, defn.UnitType)(using ctx.addNotNullInfo(nni)))
      val coreThunk = makeThunk(coreCps, resCpsType, coreCps.span)
      val finThunk = makeThunk(finCps, cpsApplied(mJoin, defn.UnitType), finCps.span)
      val tfSym = mod.info.member(termName("tryFinally")).symbol
      val mTpt = tpd.TypeTree(mJoin, inferred = true).withSpan(tree.span)
      val aTpt = tpd.TypeTree(aJoin, inferred = true).withSpan(tree.span)
      tpd.TypeApply(cpsModuleRef(tree.span).select(tfSym).withSpan(tree.span), List(mTpt, aTpt))
        .withSpan(tree.span)
        .appliedToArgs(List(coreThunk, finThunk))
        .withSpan(tree.span)

  // ---------------------------------------------------------------------------
  // Applications: short-circuit && / || and strict left-to-right CBV order
  // ---------------------------------------------------------------------------

  private def isTrivialExpr(tree: tpd.Tree)(using Context): Boolean = tree match
    case _: tpd.Literal | _: tpd.This | _: tpd.Super => true
    case id: tpd.Ident =>
      val sym = id.symbol
      sym.exists &&
      !sym.is(Mutable) &&
      !sym.is(Lazy) &&
      (!sym.is(Method) || sym.is(Module) || sym.is(ParamAccessor))
    case sel: tpd.Select =>
      val sym = sel.symbol
      sym.exists && (sym.is(Package) || sym.is(Module))
    case _ => false

  private def isLiftableExpr(tree: tpd.Tree)(using Context): Boolean =
    tree.isTerm &&
    !isTrivialExpr(tree) &&
    !tree.isInstanceOf[tpd.New | tpd.Super | tpd.This | tpd.TypeTree | tpd.NamedArg] &&
    !tree.symbol.is(Package) &&
    !tree.symbol.is(Module) &&
    tree.tpe.exists &&
    !tree.tpe.isError &&
    tree.tpe.widen.isValueType &&
    !tree.tpe.isRepeatedParam

  private def isByNameParam(fun: tpd.Tree, idx: Int)(using Context): Boolean =
    fun.tpe.widen match
      case mt: MethodType if idx < mt.paramInfos.length =>
        mt.paramInfos(idx).isInstanceOf[ExprType]
      case _ => false

  /** Preserve strict left-to-right evaluation order for right-associative infix
   *  operators (e.g. `f(h) :: mapCps(t)(f)`), since Scala's `desugar.binop`
   *  otherwise types the right operand before the left operand.
   */
  override def typedInfixOp(tree: untpd.InfixOp, pt: Type)(using Context): tpd.Tree =
    val frameOpt = currentFrame
    if frameOpt.isDefined
      && cpsClass.exists
      && !isTypeOrPattern
      && !ctx.mode.is(Mode.QuotedExprPattern)
      && tree.op.name.isRightAssocOperatorName
      && !tree.left.isInstanceOf[untpd.TypedSplice]
    then
      val frame = frameOpt.get
      val comm = ctx.typerState.isGlobalCommittable
      val specArg = curSpecArg
      val l1 = typedExpr(tree.left, WildcardType)(using withoutTailTree)
      val beforeR = frame.bufLength(comm)
      val liftedOpt: Option[(tpd.ValDef, FrameEntry.Val)] =
        if isLiftableExpr(l1) then
          val sym = newSymbol(
            frame.owner,
            frame.freshValName(),
            Synthetic | Local,
            l1.tpe.widen,
            NoSymbol,
            tree.left.span
          )
          val vdef = tpd.ValDef(sym, l1.changeNonLocalOwners(sym), inferred = true).withSpan(tree.left.span)
          val entry = FrameEntry.Val(vdef, ctx.typerState)
          frame.pushEntry(entry, comm, specArg)
          Some((vdef, entry))
        else None

      val lSplice = liftedOpt match
        case Some((vdef, _)) => untpd.TypedSplice(tpd.ref(vdef.symbol).withSpan(tree.left.span)).withSpan(tree.left.span)
        case None            => untpd.TypedSplice(l1).withSpan(tree.left.span)

      val app = super.typedInfixOp(
        untpd.cpy.InfixOp(tree)(lSplice, tree.op, tree.right).asInstanceOf[untpd.InfixOp],
        pt
      )

      liftedOpt match
        case Some((vdef, entry)) if frame.activeBindCountSince(beforeR, ctx.typerState, comm) == 0 =>
          frame.removeEntry(entry, comm)
          tpd.Block(List(vdef), app).withSpan(tree.span).changeNonLocalOwners(ctx.owner)
        case _ =>
          app
    else
      super.typedInfixOp(tree, pt)

  /** Preserve strict left-to-right evaluation order for field assignments
   *  `getObj().field = shift(...)` by lifting an effectful LHS receiver before
   *  typing the RHS.
   */
  override def typedAssign(tree: untpd.Assign, pt: Type)(using Context): tpd.Tree =
    val frameOpt = currentFrame
    if frameOpt.isDefined && cpsClass.exists && !isTypeOrPattern then
      tree.lhs match
        case sel @ untpd.Select(qual, name) if !qual.isInstanceOf[untpd.TypedSplice] =>
          val frame = frameOpt.get
          val comm = ctx.typerState.isGlobalCommittable
          val specArg = curSpecArg
          val qual1 = typedExpr(qual, WildcardType)(using withoutTailTree)
          val beforeR = frame.bufLength(comm)
          val liftedOpt: Option[(tpd.ValDef, FrameEntry.Val)] =
            if isLiftableExpr(qual1) then
              val sym = newSymbol(
                frame.owner,
                frame.freshValName(),
                Synthetic | Local,
                qual1.tpe.widen,
                NoSymbol,
                qual.span
              )
              val vdef = tpd.ValDef(sym, qual1.changeNonLocalOwners(sym), inferred = true).withSpan(qual.span)
              val entry = FrameEntry.Val(vdef, ctx.typerState)
              frame.pushEntry(entry, comm, specArg)
              Some((vdef, entry))
            else None

          val qSplice = liftedOpt match
            case Some((vdef, _)) => untpd.TypedSplice(tpd.ref(vdef.symbol).withSpan(qual.span)).withSpan(qual.span)
            case None            => untpd.TypedSplice(qual1).withSpan(qual.span)

          val res = super.typedAssign(
            untpd.cpy.Assign(tree)(untpd.cpy.Select(sel)(qSplice, name), tree.rhs).asInstanceOf[untpd.Assign],
            pt
          )

          liftedOpt match
            case Some((vdef, entry)) if frame.activeBindCountSince(beforeR, ctx.typerState, comm) == 0 =>
              frame.removeEntry(entry, comm)
              tpd.Block(List(vdef), res).withSpan(tree.span).changeNonLocalOwners(ctx.owner)
            case _ =>
              res
        case _ =>
          super.typedAssign(tree, pt)
    else
      super.typedAssign(tree, pt)

  override def typedApply(tree: untpd.Apply, pt: Type)(using Context): tpd.Tree =
    val frameOpt = currentFrame
    if frameOpt.isEmpty || !cpsClass.exists || isTypeOrPattern then
      return super.typedApply(tree, pt)

    // Short-circuit Boolean `&&` and `||` when inside a CpsFrame so a CPS
    // computation on the RHS only runs when the LHS doesn't short-circuit.
    tree match
      case untpd.Apply(sel @ untpd.Select(qual, name), List(rhs))
        if name == nme.ZAND || name == nme.ZOR =>
        val qual1 = typedExpr(qual, WildcardType)(using withoutTailTree)
        if qual1.tpe.widen.isRef(defn.BooleanClass) then
          val splicedQual = untpd.TypedSplice(qual1).withSpan(qual.span)
          val ifTree =
            if name == nme.ZAND then
              untpd.If(splicedQual, rhs, untpd.Literal(Constant(false)).withSpan(tree.span.endPos)).withSpan(tree.span)
            else
              untpd.If(splicedQual, untpd.Literal(Constant(true)).withSpan(tree.span.endPos), rhs).withSpan(tree.span)
          return typedIf(ifTree, pt)
        else
          val rewritten = untpd.cpy.Apply(tree)(untpd.cpy.Select(sel)(untpd.TypedSplice(qual1).withSpan(qual.span), name), List(rhs))
          return typedApplyWithCbv(rewritten, pt, frameOpt.get)
      case _ =>
        typedApplyWithCbv(tree, pt, frameOpt.get)

  private def isShiftFun(fun: untpd.Tree)(using Context): Boolean = fun match
    case id: untpd.Ident      => id.name == termName("shift")
    case sel: untpd.Select    => sel.name == termName("shift")
    case _                    => false

  /** Extract a usable concrete answer-type hint from `frame.expectedCps`,
   *  including when `reset`'s `?M` type variable already has a concrete
   *  upper bound from an enclosing expected return type (e.g. `def f(): Int = reset { ... }`).
   */
  private def answerTypeHint(frame: CpsFrame)(using Context): Type =
    val fallback = if frame.inheritedMHint.exists then frame.inheritedMHint else WildcardType
    frame.expectedCps match
      case Some((mExp, _)) =>
        val d = mExp.dealias
        d match
          case tv: TypeVar if !tv.isInstantiated =>
            val b = TypeComparer.bounds(tv.origin)
            if b.lo.exists && !b.lo.isRef(defn.NothingClass) && isFullyDefined(b.lo, ForceDegree.none) then
              b.lo
            else if b.hi.exists
              && !b.hi.isRef(defn.AnyClass)
              && !b.hi.isRef(defn.ObjectClass)
              && !b.hi.isRef(defn.AnyValClass)
              && isFullyDefined(b.hi, ForceDegree.none)
            then
              b.hi
            else fallback
          case _ =>
            // Return `d` even when partially defined (e.g. `Int => ?R` in `handleReader(10)`)
            // so `unwrapNonTail` can unify known type arguments like `E = Int`.
            d
      case None =>
        fallback

  private def typedApplyWithCbv(tree: untpd.Apply, pt: Type, frame: CpsFrame)(using Context): tpd.Tree =
    // Propagate known answer type `M` from `frame.expectedCps` and expected
    // value type `pt` into unannotated `shift(k => ...)` calls, and mark the
    // context so `typedFunctionValue` permits `k: ?A => ?M`.
    if isShiftFun(tree.fun) && tree.args.length == 1 then
      val hintPtOpt: Option[Type] = extractExpectedCps(pt) match
        case None =>
          val mHint = answerTypeHint(frame)
          val aHint =
            if pt.isValueType && isFullyDefined(pt, ForceDegree.none) then pt
            else WildcardType
          if mHint.ne(WildcardType) || aHint.ne(WildcardType) then
            Some(cpsApplied(mHint, aHint))
          else None
        case Some((mPt, aPt)) if mPt.dealias.isInstanceOf[TypeVar] && !isFullyDefined(mPt.dealias, ForceDegree.none) =>
          val mHint = answerTypeHint(frame)
          if mHint.ne(WildcardType) then Some(cpsApplied(mHint, aPt))
          else None
        case _ => None

      hintPtOpt match
        case Some(cpsPt) =>
          return Typer.tryEither {
            val sCtx = ctx.withProperty(InShiftArgKey, Some(java.lang.Boolean.TRUE))
            val res = typedApplyCore(tree, cpsPt, frame)(using sCtx)
            if extractCps(res.tpe).isDefined then res
            else
              // Not actually `cps.shift` (e.g., user-defined `shift`); fall back
              typedApplyCore(tree, pt, frame)
          } { (_, _) =>
            val sCtx = ctx.withProperty(InShiftArgKey, Some(java.lang.Boolean.TRUE))
            typedApplyCore(tree, pt, frame)(using sCtx)
          }
        case None =>
          val sCtx = ctx.withProperty(InShiftArgKey, Some(java.lang.Boolean.TRUE))
          return typedApplyCore(tree, pt, frame)(using sCtx)

    typedApplyCore(tree, pt, frame)

  /** Promote any `FunProto`-cached speculative entries (recorded during
   *  non-committable overload `explore`) whose symbols are referenced by `res`
   *  into `frame.entries` at the exact source argument positions.
   */
  private def promoteSpeculativeEntries(
      res: tpd.Tree,
      watcher: ApplyWatcher,
      beforeEntries: Int,
      frame: CpsFrame
  )(using Context): Unit =
    if frame.specEntries.isEmpty then return

    // Index all defined symbols in `specEntries`
    val symToSpecIdx = new mutable.HashMap[Symbol, Int]
    var idx = 0
    while idx < frame.specEntries.length do
      val dsym = frame.specEntries(idx).entry.definedSym
      if dsym.exists && !frame.bindSyms.contains(dsym) then
        symToSpecIdx(dsym) = idx
      idx += 1
    if symToSpecIdx.isEmpty then return

    // Find all `(typerState, specArg)` groups reachable from `res` (transitively)
    val matchedGroups = new mutable.HashSet[(TyperState, untpd.Tree)]
    val worklist = new mutable.Queue[tpd.Tree]
    worklist.enqueue(res)
    while worklist.nonEmpty do
      val cur = worklist.dequeue()
      cur.foreachSubTree {
        case id: tpd.Ident =>
          symToSpecIdx.get(id.symbol).foreach { sIdx =>
            val se = frame.specEntries(sIdx)
            val key = (se.entry.typerState, se.specArg)
            if !matchedGroups.contains(key) then
              matchedGroups += key
              var k = 0
              while k < frame.specEntries.length do
                val se2 = frame.specEntries(k)
                if se2.entry.typerState.eq(key._1) && se2.specArg.eq(key._2) then
                  se2.entry.rhsTrees.foreach(worklist.enqueue)
                k += 1
          }
        case _ =>
      }

    if matchedGroups.isEmpty then return

    // Partition `specEntries` into promoted (preserving exact recorded order) and remaining
    val promotedByArg = new mutable.HashMap[Int, mutable.ListBuffer[FrameEntry]]
    val promotedOther = new mutable.ListBuffer[FrameEntry]
    val remaining = new mutable.ListBuffer[SpecEntry]
    for se <- frame.specEntries do
      val key = (se.entry.typerState, se.specArg)
      if matchedGroups.contains(key) then
        val restamped = se.entry.withTyperState(ctx.typerState)
        restamped match
          case b: FrameEntry.Bind =>
            frame.bindSyms += b.paramSym
            frame.specBindSyms -= b.paramSym
          case _ => ()
        val argIdx = watcher.indexOfArg(se.specArg)
        if argIdx >= 0 then
          promotedByArg.getOrElseUpdate(argIdx, new mutable.ListBuffer[FrameEntry]) += restamped
        else
          promotedOther += restamped
      else
        remaining += se

    frame.specEntries.clear()
    frame.specEntries ++= remaining

    // Helper: splice `es` into `frame.entries` at `insertIdx` and bump watcher indices >= insertIdx
    def spliceAt(insertIdx: Int, es: List[FrameEntry], minArgToBump: Int): Unit =
      val safeIdx = math.min(math.max(0, insertIdx), frame.entries.length)
      frame.entries.insertAll(safeIdx, es)
      var m = minArgToBump
      while m < watcher.argStartIdx.length do
        if watcher.argStartIdx(m) >= safeIdx then
          watcher.argStartIdx(m) += es.length
        m += 1

    if promotedOther.nonEmpty then
      spliceAt(beforeEntries, promotedOther.toList, 0)

    // Splice per-argument promoted entries in left-to-right argument order
    val nArgs = watcher.argTrees.length
    var argI = 0
    while argI < nArgs do
      promotedByArg.get(argI).foreach { buf =>
        val es = buf.toList
        // Place right before the next already-recorded later argument, or at end
        var insertIdx = frame.entries.length
        var k = argI + 1
        while k < nArgs && insertIdx == frame.entries.length do
          if watcher.argStartIdx(k) >= 0 then insertIdx = watcher.argStartIdx(k)
          k += 1
        if watcher.argStartIdx(argI) < 0 then
          watcher.argStartIdx(argI) = insertIdx
        spliceAt(insertIdx, es, argI + 1)
      }
      argI += 1

  /** Report an error if any CPS `Bind` escaped from inside a pure by-name
   *  argument (`=> T` where `T` is not `CPS[M, A]`).
   */
  private def checkByNameEscapes(
      res: tpd.Tree,
      beforeEntries: Int,
      frame: CpsFrame
  )(using Context): Unit =
    if !ctx.typerState.isGlobalCommittable then return
    val callBindSyms = new mutable.HashSet[Symbol]
    var i = math.max(0, beforeEntries)
    while i < frame.entries.length do
      frame.entries(i) match
        case b: FrameEntry.Bind if frame.isCommittedTo(b.typerState, ctx.typerState) =>
          callBindSyms += b.paramSym
        case _ => ()
      i += 1
    if callBindSyms.isEmpty then return

    def checkTree(t: tpd.Tree): Unit = t match
      case tpd.Apply(fun1, args1) =>
        args1.zipWithIndex.foreach { (argTree, idx) =>
          if isByNameParam(fun1, idx) then
            val escaped = argTree.existsSubTree {
              case id: tpd.Ident => callBindSyms.contains(id.symbol)
              case _             => false
            }
            if escaped then
              val paramTp = fun1.tpe.widen match
                case mt: MethodType if idx < mt.paramInfos.length => mt.paramInfos(idx).show
                case _                                            => "=> ?"
              report.error(
                s"CPS computation cannot escape a pure by-name argument of type $paramTp (use a by-name CPS parameter `=> CPS[M, ...]` or bind the value before the call)",
                argTree.srcPos
              )
        }
      case tpd.Block(_, expr) => checkTree(expr)
      case _                  => ()

    checkTree(res)

  private def typedApplyCore(tree: untpd.Apply, pt: Type, frame: CpsFrame)(using Context): tpd.Tree =
    // In non-tail position, if `pt` is an uninstantiated `TypeVar` (e.g.,
    // polymorphic parameter `z: ?B2` in `foldLeftCps(t, f(z, h))(f)`), avoid
    // letting `Applications.constrainResult` add `CPS[M, B] <: ?B2` before
    // `f(z, h)` unwraps to `B`. The outer `adapt` still constrains `B <: ?B2`.
    val applyPt =
      if !isTailTree(tree) then
        pt.dealias match
          case tv: TypeVar if !tv.isInstantiated => WildcardType
          case _                                 => pt
      else pt

    val comm = ctx.typerState.isGlobalCommittable
    val specArg = curSpecArg
    val beforeEntries = frame.bufLength(comm)

    val watcher = new ApplyWatcher(tree.fun, tree.args.toIndexedSeq)
    val prevWatchers = ctx.property(ApplyWatchersKey).getOrElse(Nil)
    val watchCtx = ctx.withProperty(ApplyWatchersKey, Some(watcher :: prevWatchers))
    val res = super.typedApply(tree, applyPt)(using watchCtx)

    // If overload resolution cached a speculatively typed argument via FunProto,
    // promote its recorded entries into `frame.entries` in exact source order.
    if comm then
      promoteSpeculativeEntries(res, watcher, beforeEntries, frame)
      checkByNameEscapes(res, beforeEntries, frame)

    // Determine which arguments pushed Binds (including during FunProto.typedArg's adapt)
    // by inspecting each argument's slice `[start, nextStart)` in entry order.
    val nArgs = watcher.argTrees.length
    val endTotal = frame.bufLength(comm)
    val sortedStarts = (0 until nArgs).filter(idx => watcher.argStartIdx(idx) >= 0).sortBy(watcher.argStartIdx)
    var si = 0
    while si < sortedStarts.length do
      val argIdx = sortedStarts(si)
      val start = watcher.argStartIdx(argIdx)
      val end =
        if si + 1 < sortedStarts.length then watcher.argStartIdx(sortedStarts(si + 1))
        else endTotal
      if frame.activeBindCountInRange(start, end, ctx.typerState, comm) > 0 then
        watcher.argHasBinds(argIdx) = true
      si += 1

    // Check if any argument (or anywhere in `[beforeEntries, endTotal)`) pushed a Bind
    val anyCallBind = frame.activeBindCountInRange(beforeEntries, endTotal, ctx.typerState, comm) > 0
    val firstBindArg = watcher.argHasBinds.indexWhere(identity)
    if !anyCallBind then
      return res

    def rewriteCore(core: tpd.Tree): tpd.Tree = core match
      case app @ tpd.Apply(fun1, args1) =>
        val varargSplitOpt: Option[(List[tpd.Tree], tpd.Typed, tpd.SeqLiteral, List[tpd.Tree])] =
          if args1.length == watcher.argTrees.length then None
          else args1.lastOption match
            case Some(typedVar @ tpd.Typed(seq @ tpd.SeqLiteral(elems, _), _))
              if args1.length - 1 + elems.length == watcher.argTrees.length =>
              Some((args1.init, typedVar, seq, elems))
            case _ => None

        if (args1.length != watcher.argTrees.length && varargSplitOpt.isEmpty) || firstBindArg < 0 then
          return app

        val flatArgs = varargSplitOpt match
          case Some((init, _, _, elems)) => init ++ elems
          case None                      => args1

        val insertions = new mutable.ListBuffer[(Int, FrameEntry.Val)]

        def liftToVal(expr: tpd.Tree, insertIdx: Int): tpd.Tree =
          val sym = newSymbol(
            frame.owner,
            frame.freshValName(),
            Synthetic | Local,
            expr.tpe.widen,
            NoSymbol,
            expr.span
          )
          val owned = expr.changeNonLocalOwners(sym)
          val vdef = tpd.ValDef(sym, owned, inferred = true).withSpan(expr.span)
          insertions += ((insertIdx, FrameEntry.Val(vdef, ctx.typerState)))
          tpd.ref(sym).withSpan(expr.span)

        // 1. Recursively lift receiver AND earlier curried parameter lists of `fun1`
        //    (e.g. `getObj().curried(eff(1))(shift(...))`) before `firstBindArg`.
        def liftFunPrefix(f: tpd.Tree, insertIdx: Int): tpd.Tree = f match
          case sel @ tpd.Select(qual, name) if isLiftableExpr(qual) =>
            val qualRef = liftToVal(qual, insertIdx)
            tpd.cpy.Select(sel)(qualRef, name)
          case tapp @ tpd.TypeApply(inner, targs) =>
            val inner1 = liftFunPrefix(inner, insertIdx)
            if inner1 eq inner then tapp else tpd.cpy.TypeApply(tapp)(inner1, targs)
          case innerApp @ tpd.Apply(innerFun, innerArgs) =>
            val innerFun1 = liftFunPrefix(innerFun, insertIdx)
            val innerArgs1 = innerArgs.zipWithIndex.map { (a, idx) =>
              if !isByNameParam(innerFun1, idx) then
                a match
                  case na @ tpd.NamedArg(name, inner) if isLiftableExpr(inner) =>
                    tpd.cpy.NamedArg(na)(name, liftToVal(inner, insertIdx))
                  case inner if isLiftableExpr(inner) =>
                    liftToVal(inner, insertIdx)
                  case _ => a
              else a
            }
            tpd.cpy.Apply(innerApp)(innerFun1, innerArgs1)
          case _ => f

        val firstBindIdx = watcher.argStartIdx(firstBindArg)
        val newFun =
          if firstBindIdx >= 0 then liftFunPrefix(fun1, firstBindIdx)
          else fun1

        // 2. Lift earlier non-trivial arguments (including varargs elements!) before
        //    the first subsequent argument with Binds.
        val newFlatArgs = flatArgs.zipWithIndex.map { (argTree, idx) =>
          var nextBindArg = -1
          var j = idx + 1
          while j < watcher.argHasBinds.length && nextBindArg < 0 do
            if watcher.argHasBinds(j) then nextBindArg = j
            j += 1

          val paramIdx = math.min(idx, args1.length - 1)
          if nextBindArg >= 0 && watcher.argStartIdx(nextBindArg) >= 0 && !isByNameParam(newFun, paramIdx) then
            val insertIdx = watcher.argStartIdx(nextBindArg)
            argTree match
              case na @ tpd.NamedArg(name, inner) if isLiftableExpr(inner) =>
                tpd.cpy.NamedArg(na)(name, liftToVal(inner, insertIdx))
              case inner if isLiftableExpr(inner) =>
                liftToVal(inner, insertIdx)
              case _ => argTree
          else argTree
        }

        val newArgs = varargSplitOpt match
          case Some((init, typedVar, seq, _)) =>
            val newInit = newFlatArgs.take(init.length)
            val newElems = newFlatArgs.drop(init.length)
            newInit :+ tpd.cpy.Typed(typedVar)(tpd.cpy.SeqLiteral(seq)(newElems, seq.elemtpt), typedVar.tpt)
          case None => newFlatArgs

        if insertions.nonEmpty then
          // Group by insert index and splice from highest index down so lower indices stay valid
          val grouped = insertions.toList.groupBy(_._1).toList.sortBy(-_._1)
          for (idx, group) <- grouped do
            frame.insertEntries(idx, group.map(_._2), comm, specArg)
          tpd.cpy.Apply(app)(newFun, newArgs)
        else app

      case blk @ tpd.Block(stats, expr) if stats.nonEmpty =>
        // Scala 3 desugars reordered named / default arguments as:
        //   Block(List(val x$1 = arg0, ...), f(x$2, cps$1, x$1))
        // `Applications.matchArgs` types named args in parameter order (pushing
        // Binds in parameter order), and `reorderArgs` omits ValDefs for trivial
        // `Ident(cps$k)` args. Reconstruct exact source order `0 until nArgs`
        // by combining each source arg's entry slice `[argStartIdx(i), nextStart)`
        // with its matching `stat` from `blk.stats`!
        val startIdx = math.max(0, beforeEntries)
        val count = endTotal - startIdx
        val callEntries: IndexedSeq[FrameEntry] =
          if comm then frame.entries.slice(startIdx, endTotal).toIndexedSeq
          else frame.specEntries.slice(startIdx, endTotal).map(_.entry).toIndexedSeq

        // Map each source argument `argIdx` to its slice of indices in `callEntries`
        val argSlices = Array.fill(nArgs)(List.empty[Int])
        var si2 = 0
        while si2 < sortedStarts.length do
          val aIdx = sortedStarts(si2)
          val sAbs = watcher.argStartIdx(aIdx)
          val eAbs =
            if si2 + 1 < sortedStarts.length then watcher.argStartIdx(sortedStarts(si2 + 1))
            else endTotal
          val lo = math.max(0, sAbs - startIdx)
          val hi = math.min(callEntries.length, eAbs - startIdx)
          if lo < hi then argSlices(aIdx) = (lo until hi).toList
          si2 += 1

        def argInnerSpan(t: untpd.Tree): Span = t match
          case untpd.NamedArg(_, rhs) => rhs.span
          case _                      => t.span

        def statMatchesArg(stat: tpd.Tree, aIdx: Int): Boolean =
          val fullSp = watcher.argTrees(aIdx).span
          val innerSp = argInnerSpan(watcher.argTrees(aIdx))
          stat match
            case vd: tpd.ValDef =>
              vd.rhs.span == innerSp || vd.rhs.span == fullSp || vd.span == innerSp || vd.span == fullSp
            case _ =>
              stat.span == innerSp || stat.span == fullSp

        val emittedEntry = new Array[Boolean](callEntries.length)
        val emittedStat = new Array[Boolean](stats.length)
        val statsArr = stats.toIndexedSeq
        val reordered = new mutable.ListBuffer[FrameEntry]

        // Lift receiver of `expr` before everything in `reordered` if needed
        val receiverEntries = new mutable.ListBuffer[FrameEntry]
        val expr1 = expr match
          case app @ tpd.Apply(fun1, args1) =>
            def liftRec(f: tpd.Tree): tpd.Tree = f match
              case sel @ tpd.Select(qual, name) if isLiftableExpr(qual) =>
                val sym = newSymbol(frame.owner, frame.freshValName(), Synthetic | Local, qual.tpe.widen, NoSymbol, qual.span)
                val vdef = tpd.ValDef(sym, qual.changeNonLocalOwners(sym), inferred = true).withSpan(qual.span)
                receiverEntries += FrameEntry.Val(vdef, ctx.typerState)
                tpd.cpy.Select(sel)(tpd.ref(sym).withSpan(qual.span), name)
              case tapp @ tpd.TypeApply(inner, targs) =>
                val inner1 = liftRec(inner)
                if inner1 eq inner then tapp else tpd.cpy.TypeApply(tapp)(inner1, targs)
              case _ => f
            val newFun1 = liftRec(fun1)
            if newFun1 eq fun1 then app else tpd.cpy.Apply(app)(newFun1, args1)
          case _ => expr

        reordered ++= receiverEntries

        // Emit each source argument `0 until nArgs` in exact source order:
        // first its `callEntries` slice (Binds / lifted Vals), then its matching `blk.stats` ValDef!
        var srcI = 0
        while srcI < nArgs do
          for k <- argSlices(srcI) do
            if !emittedEntry(k) then
              emittedEntry(k) = true
              reordered += callEntries(k)
          var stI = 0
          while stI < statsArr.length do
            if !emittedStat(stI) && statMatchesArg(statsArr(stI), srcI) then
              emittedStat(stI) = true
              val ownedStat = statsArr(stI).changeNonLocalOwners(frame.owner)
              val fe: FrameEntry = ownedStat match
                case vd: tpd.ValDef => FrameEntry.Val(vd, ctx.typerState)
                case other          => FrameEntry.Stat(other, ctx.typerState)
              reordered += fe
            stI += 1
          srcI += 1

        // Emit any remaining entries or default-arg stats after source arguments
        var rk = 0
        while rk < callEntries.length do
          if !emittedEntry(rk) then
            emittedEntry(rk) = true
            reordered += callEntries(rk)
          rk += 1
        var rs = 0
        while rs < statsArr.length do
          if !emittedStat(rs) then
            emittedStat(rs) = true
            val ownedStat = statsArr(rs).changeNonLocalOwners(frame.owner)
            val fe: FrameEntry = ownedStat match
              case vd: tpd.ValDef => FrameEntry.Val(vd, ctx.typerState)
              case other          => FrameEntry.Stat(other, ctx.typerState)
            reordered += fe
          rs += 1

        // Replace `[startIdx, endTotal)` with `reordered`
        if comm then
          if count > 0 then frame.entries.remove(startIdx, count)
          frame.entries.insertAll(startIdx, reordered)
        else
          if count > 0 then frame.specEntries.remove(startIdx, count)
          frame.specEntries.insertAll(startIdx, reordered.map(SpecEntry(_, specArg)))

        expr1

      case blk @ tpd.Block(stats, expr) =>
        val expr1 = rewriteCore(expr)
        if expr1 eq expr then blk else tpd.cpy.Block(blk)(stats, expr1)

      case other => other

    rewriteCore(res)
