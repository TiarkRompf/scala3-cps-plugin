package cpstests

import cps.*

/** CPS-driven Symbolic Execution and Abstract Definitional Interpreters,
 *  inspired by Guannan Wei et al.:
 *   - "Refunctionalization of Abstract Abstract Machines" (ICFP 2018)
 *   - "Staged Abstract Interpreters" (OOPSLA 2019)
 *   - "Compiling Symbolic Execution with Staging and Algebraic Effects" (OOPSLA 2020)
 */
object SymExecTests:

  // ===========================================================================
  // Part 1: Direct-style CPS Symbolic Execution Engine
  //         State + path conditions + infeasible-path pruning + `while` loops
  // ===========================================================================

  enum Expr:
    case Lit(n: Int)
    case Var(name: String)
    case Add(l: Expr, r: Expr)
    case Sub(l: Expr, r: Expr)
    case Lt(l: Expr, r: Expr)
    case Eq(l: Expr, r: Expr)

  enum Stmt:
    case Skip
    case Assign(name: String, rhs: Expr)
    case Seq(a: Stmt, b: Stmt)
    case If(cond: Expr, thenS: Stmt, elseS: Stmt)
    case While(cond: Expr, body: Stmt)
    case Assert(cond: Expr, tag: String)

  // Symbolic expressions & atomic linear bounds over symbolic integer inputs
  enum SVal:
    case Conc(n: Int)
    case Sym(name: String)
    case SAdd(l: SVal, r: SVal)
    case SSub(l: SVal, r: SVal)

  enum Cond:
    case SLt(l: SVal, r: SVal)
    case SGe(l: SVal, r: SVal)
    case SEq(l: SVal, r: SVal)
    case SNe(l: SVal, r: SVal)

    def negate: Cond = this match
      case SLt(l, r) => SGe(l, r)
      case SGe(l, r) => SLt(l, r)
      case SEq(l, r) => SNe(l, r)
      case SNe(l, r) => SEq(l, r)

  final case class SymState(
      env: Map[String, SVal],
      pc: List[Cond],
      errors: List[String]
  )

  /** Lightweight interval / equality satisfiability checker for linear
   *  constraints of the form `x + c < k`, `x + c >= k`, `x + c == k`, `x + c != k`.
   */
  private def asVarPlusOffset(v: SVal): Option[(String, Int)] = v match
    case SVal.Sym(x)                   => Some((x, 0))
    case SVal.SAdd(a, SVal.Conc(c))    => asVarPlusOffset(a).map((x, o) => (x, o + c))
    case SVal.SAdd(SVal.Conc(c), a)    => asVarPlusOffset(a).map((x, o) => (x, o + c))
    case SVal.SSub(a, SVal.Conc(c))    => asVarPlusOffset(a).map((x, o) => (x, o - c))
    case _                             => None

  private def isSat(pc: List[Cond]): Boolean =
    // Track per-variable [lo, hi] inclusive integer interval and excluded values
    var lo = Map.empty[String, Long]
    var hi = Map.empty[String, Long]
    var neq = Map.empty[String, Set[Long]]

    def updateLo(x: String, v: Long): Unit =
      lo = lo.updated(x, math.max(lo.getOrElse(x, Long.MinValue / 4), v))
    def updateHi(x: String, v: Long): Unit =
      hi = hi.updated(x, math.min(hi.getOrElse(x, Long.MaxValue / 4), v))

    var rem = pc
    while rem.nonEmpty do
      val c = rem.head
      rem = rem.tail
      c match
        case Cond.SLt(SVal.Conc(a), SVal.Conc(b)) => if !(a < b) then return false
        case Cond.SGe(SVal.Conc(a), SVal.Conc(b)) => if !(a >= b) then return false
        case Cond.SEq(SVal.Conc(a), SVal.Conc(b)) => if !(a == b) then return false
        case Cond.SNe(SVal.Conc(a), SVal.Conc(b)) => if !(a != b) then return false
        case Cond.SLt(l, SVal.Conc(k)) =>
          asVarPlusOffset(l).foreach((x, o) => updateHi(x, k.toLong - o - 1L))
        case Cond.SLt(SVal.Conc(k), r) =>
          asVarPlusOffset(r).foreach((x, o) => updateLo(x, k.toLong - o + 1L))
        case Cond.SGe(l, SVal.Conc(k)) =>
          asVarPlusOffset(l).foreach((x, o) => updateLo(x, k.toLong - o))
        case Cond.SGe(SVal.Conc(k), r) =>
          asVarPlusOffset(r).foreach((x, o) => updateHi(x, k.toLong - o))
        case Cond.SEq(l, SVal.Conc(k)) =>
          asVarPlusOffset(l).foreach { (x, o) => updateLo(x, k.toLong - o); updateHi(x, k.toLong - o) }
        case Cond.SEq(SVal.Conc(k), r) =>
          asVarPlusOffset(r).foreach { (x, o) => updateLo(x, k.toLong - o); updateHi(x, k.toLong - o) }
        case Cond.SNe(l, SVal.Conc(k)) =>
          asVarPlusOffset(l).foreach((x, o) => neq = neq.updated(x, neq.getOrElse(x, Set.empty) + (k.toLong - o)))
        case Cond.SNe(SVal.Conc(k), r) =>
          asVarPlusOffset(r).foreach((x, o) => neq = neq.updated(x, neq.getOrElse(x, Set.empty) + (k.toLong - o)))
        case _ => ()

    val vars = lo.keySet ++ hi.keySet ++ neq.keySet
    vars.forall { x =>
      val l = lo.getOrElse(x, Long.MinValue / 4)
      val h = hi.getOrElse(x, Long.MaxValue / 4)
      if l > h then false
      else if l == h then !neq.getOrElse(x, Set.empty).contains(l)
      else true
    }

  private def simplifyAdd(l: SVal, r: SVal): SVal = (l, r) match
    case (SVal.Conc(a), SVal.Conc(b)) => SVal.Conc(a + b)
    case (v, SVal.Conc(0))            => v
    case (SVal.Conc(0), v)            => v
    case _                            => SVal.SAdd(l, r)

  private def simplifySub(l: SVal, r: SVal): SVal = (l, r) match
    case (SVal.Conc(a), SVal.Conc(b)) => SVal.Conc(a - b)
    case (v, SVal.Conc(0))            => v
    case _                            => SVal.SSub(l, r)

  // CPS effect: state + nondeterministic path collecting semantics
  type SymAns[R] = SymState => List[(SymState, R)]

  def getSt[R]: CPS[SymAns[R], SymState] =
    shift(k => st => k(st)(st))

  def putSt[R](st: SymState): CPS[SymAns[R], Unit] =
    shift(k => _ => k(())(st))

  /** Fork execution on a symbolic condition, pruning unsatisfiable branches. */
  def forkCond[R](cond: Cond): CPS[SymAns[R], Boolean] =
    shift { k => st =>
      val tPc = cond :: st.pc
      val fPc = cond.negate :: st.pc
      val tRes = if isSat(tPc) then k(true)(st.copy(pc = tPc)) else Nil
      val fRes = if isSat(fPc) then k(false)(st.copy(pc = fPc)) else Nil
      tRes ++ fRes
    }

  def runSym[R](initEnv: Map[String, SVal])(body: CPS[SymAns[R], R]): List[(SymState, R)] =
    body.run(r => st => List((st, r)))(SymState(initEnv, Nil, Nil))

  def evalVal(e: Expr, env: Map[String, SVal]): SVal = e match
    case Expr.Lit(n)    => SVal.Conc(n)
    case Expr.Var(x)    => env.getOrElse(x, SVal.Sym(x))
    case Expr.Add(l, r) => simplifyAdd(evalVal(l, env), evalVal(r, env))
    case Expr.Sub(l, r) => simplifySub(evalVal(l, env), evalVal(r, env))
    case _              => sys.error(s"Not an integer expression: $e")

  def evalCond(e: Expr, env: Map[String, SVal]): Cond = e match
    case Expr.Lt(l, r) => Cond.SLt(evalVal(l, env), evalVal(r, env))
    case Expr.Eq(l, r) => Cond.SEq(evalVal(l, env), evalVal(r, env))
    case _             => sys.error(s"Not a boolean condition: $e")

  /** Direct-style symbolic execution interpreter (uses `while` + `forkCond`!). */
  def execStmt(s: Stmt): CPS[SymAns[Unit], Unit] = s match
    case Stmt.Skip => ()
    case Stmt.Assign(name, rhs) =>
      val st = getSt
      val v = evalVal(rhs, st.env)
      putSt(st.copy(env = st.env.updated(name, v)))
    case Stmt.Seq(a, b) =>
      execStmt(a)
      execStmt(b)
    case Stmt.If(cond, thenS, elseS) =>
      val st = getSt
      if forkCond(evalCond(cond, st.env)) then execStmt(thenS)
      else execStmt(elseS)
    case Stmt.While(cond, body) =>
      // Uses our CPS `while` loop directly with symbolic condition forking!
      while forkCond(evalCond(cond, getSt.env)) do
        execStmt(body)
    case Stmt.Assert(cond, tag) =>
      val st = getSt
      if !forkCond(evalCond(cond, st.env)) then
        val cur = getSt
        putSt(cur.copy(errors = tag :: cur.errors))

  // ===========================================================================
  // Part 2: Sign-Domain Abstract Definitional Interpreter (Wei et al. ICFP '18)
  //         Higher-order language with CPS collecting semantics `Set[Sign]`
  // ===========================================================================

  enum Sign:
    case Neg, Zero, Pos

  enum AExpr:
    case ALit(n: Int)
    case AVar(name: String)
    case ANeg(e: AExpr)
    case AAdd(l: AExpr, r: AExpr)
    case AMul(l: AExpr, r: AExpr)
    case AIfPos(cond: AExpr, thenE: AExpr, elseE: AExpr)
    case ALet(name: String, rhs: AExpr, body: AExpr)
    case ALam(param: String, body: AExpr)
    case AApp(fn: AExpr, arg: AExpr)

  enum AVal:
    case VSign(s: Sign)
    case VClo(param: String, body: AExpr, env: Map[String, AVal])

  def chooseSign[R](signs: Set[Sign]): CPS[Set[R], Sign] =
    shift(k => signs.flatMap(k))

  def absNeg(s: Sign): Sign = s match
    case Sign.Neg  => Sign.Pos
    case Sign.Zero => Sign.Zero
    case Sign.Pos  => Sign.Neg

  def absAdd(a: Sign, b: Sign): Set[Sign] = (a, b) match
    case (Sign.Zero, x)          => Set(x)
    case (x, Sign.Zero)          => Set(x)
    case (Sign.Pos, Sign.Pos)    => Set(Sign.Pos)
    case (Sign.Neg, Sign.Neg)    => Set(Sign.Neg)
    case (Sign.Pos, Sign.Neg)    => Set(Sign.Neg, Sign.Zero, Sign.Pos)
    case (Sign.Neg, Sign.Pos)    => Set(Sign.Neg, Sign.Zero, Sign.Pos)

  def absMul(a: Sign, b: Sign): Sign = (a, b) match
    case (Sign.Zero, _) | (_, Sign.Zero) => Sign.Zero
    case (Sign.Pos, Sign.Pos)            => Sign.Pos
    case (Sign.Neg, Sign.Neg)            => Sign.Pos
    case _                               => Sign.Neg

  def evalAbs(e: AExpr, env: Map[String, AVal]): CPS[Set[Sign], AVal] = e match
    case AExpr.ALit(n) =>
      val s = if n < 0 then Sign.Neg else if n == 0 then Sign.Zero else Sign.Pos
      AVal.VSign(s)
    case AExpr.AVar(x) =>
      env(x)
    case AExpr.ANeg(sub) =>
      val AVal.VSign(s) = evalAbs(sub, env): @unchecked
      AVal.VSign(absNeg(s))
    case AExpr.AAdd(l, r) =>
      val AVal.VSign(sl) = evalAbs(l, env): @unchecked
      val AVal.VSign(sr) = evalAbs(r, env): @unchecked
      AVal.VSign(chooseSign(absAdd(sl, sr)))
    case AExpr.AMul(l, r) =>
      val AVal.VSign(sl) = evalAbs(l, env): @unchecked
      val AVal.VSign(sr) = evalAbs(r, env): @unchecked
      AVal.VSign(absMul(sl, sr))
    case AExpr.AIfPos(cond, thenE, elseE) =>
      val AVal.VSign(sc) = evalAbs(cond, env): @unchecked
      if sc == Sign.Pos then evalAbs(thenE, env)
      else evalAbs(elseE, env)
    case AExpr.ALet(name, rhs, body) =>
      val v = evalAbs(rhs, env)
      evalAbs(body, env.updated(name, v))
    case AExpr.ALam(param, body) =>
      AVal.VClo(param, body, env)
    case AExpr.AApp(fn, arg) =>
      val AVal.VClo(param, body, cloEnv) = evalAbs(fn, env): @unchecked
      val v = evalAbs(arg, env)
      evalAbs(body, cloEnv.updated(param, v))

  def analyzeSign(e: AExpr, inputs: Map[String, Set[Sign]]): Set[Sign] = reset {
    def bindInputs(rem: List[(String, Set[Sign])], env: Map[String, AVal]): CPS[Set[Sign], Map[String, AVal]] =
      rem match
        case Nil => env
        case (name, domain) :: rest =>
          val s = chooseSign(domain)
          bindInputs(rest, env.updated(name, AVal.VSign(s)))
    val env = bindInputs(inputs.toList, Map.empty)
    val AVal.VSign(res) = evalAbs(e, env): @unchecked
    Set(res)
  }

  // ===========================================================================
  // Test runner
  // ===========================================================================

  def runAll(check: [A] => (String, A, A) => Unit): Unit =
    import Expr.*, Stmt.*

    // 1.1 Symbolic execution finds a bug on one feasible branch and proves the other safe:
    //     if (x < 10) { y = x + 1; assert(y < 11, "safe"); assert(y != 5, "bug-at-x=4") }
    //     else        { if (x < 5) assert(0 == 1, "unreachable") else skip }
    val prog1 = If(
      Lt(Var("x"), Lit(10)),
      Seq(
        Assign("y", Add(Var("x"), Lit(1))),
        Seq(
          Assert(Lt(Var("y"), Lit(11)), "safe"),
          Assert(Eq(Var("y"), Lit(5)), "not-5") // fails when x != 4, passes when x == 4
        )
      ),
      If(
        Lt(Var("x"), Lit(5)),
        Assert(Eq(Lit(0), Lit(1)), "unreachable"),
        Skip
      )
    )
    val paths1 = runSym(Map("x" -> SVal.Sym("x")))(execStmt(prog1))
    val allErrors1 = paths1.flatMap(_._1.errors).toSet
    check("SymExec: prunes infeasible branch (never triggers unreachable)",
      allErrors1.contains("unreachable"), false)
    check("SymExec: proves y < 11 holds whenever x < 10 (never triggers safe)",
      allErrors1.contains("safe"), false)
    check("SymExec: discovers reachable assertion failure (not-5)",
      allErrors1.contains("not-5"), true)
    check("SymExec: explores exact 3 feasible paths (x<10 & x==4, x<10 & x!=4, x>=10)",
      paths1.size, 3)

    // 1.2 Symbolic execution with a `while` loop over bounded symbolic input:
    //     if (0 <= n && n < 4) { i = 0; sum = 0; while (i < n) { sum = sum + 2; i = i + 1 } }
    //     Explores n=0 (sum=0), n=1 (sum=2), n=2 (sum=4), n=3 (sum=6)!
    val loopProg = If(
      Lt(Var("n"), Lit(4)),
      If(
        Lt(Var("n"), Lit(0)),
        Skip,
        Seq(
          Assign("i", Lit(0)),
          Seq(
            Assign("sum", Lit(0)),
            While(
              Lt(Var("i"), Var("n")),
              Seq(
                Assign("sum", Add(Var("sum"), Lit(2))),
                Assign("i", Add(Var("i"), Lit(1)))
              )
            )
          )
        )
      ),
      Skip
    )
    val loopPaths = runSym(Map("n" -> SVal.Sym("n")))(execStmt(loopProg))
    val sums = loopPaths.flatMap(_._1.env.get("sum")).collect { case SVal.Conc(k) => k }.toSet
    check("SymExec while: symbolic loop explores sums {0, 2, 4, 6} for 0 <= n < 4",
      sums, Set(0, 2, 4, 6))

    // 2.1 Sign-domain abstract definitional interpreter (higher-order + CPS collecting)
    import AExpr.*
    val allSigns = Set(Sign.Neg, Sign.Zero, Sign.Pos)

    // (x => x * x)(a) for arbitrary sign a  ==>  always {Zero, Pos} (never Neg!)
    val squareApp = AApp(ALam("x", AMul(AVar("x"), AVar("x"))), AVar("a"))
    check("AbsInterp: square(any sign) => {Zero, Pos}",
      analyzeSign(squareApp, Map("a" -> allSigns)),
      Set(Sign.Zero, Sign.Pos))

    // (x => if x > 0 then x * x else (-x) * (-x) + 1)(a)  ==>  always {Pos}!
    val alwaysPos = AApp(
      ALam("x", AIfPos(
        AVar("x"),
        AMul(AVar("x"), AVar("x")),
        AAdd(AMul(ANeg(AVar("x")), ANeg(AVar("x"))), ALit(1))
      )),
      AVar("a")
    )
    check("AbsInterp: path-sensitive always-positive higher-order function => {Pos}",
      analyzeSign(alwaysPos, Map("a" -> allSigns)),
      Set(Sign.Pos))

    // Pos + Neg forks into all 3 signs via CPS nondeterminism
    val ambigAdd = AAdd(AVar("a"), AVar("b"))
    check("AbsInterp: Pos + Neg => {Neg, Zero, Pos}",
      analyzeSign(ambigAdd, Map("a" -> Set(Sign.Pos), "b" -> Set(Sign.Neg))),
      allSigns)
