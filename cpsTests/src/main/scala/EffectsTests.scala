package cpstests

import cps.*

/** Algebraic Effects & Handlers encoded directly on the CPS hierarchy:
 *   1. Level-1 handlers: Reader, Emit, State (with `while`), Fail, Amb
 *   2. Plotkin-Pretnar effect signatures: Deep vs. Shallow handlers
 *      (resumable exceptions: abort vs. resume-with-default vs. shallow intercept-first)
 *   3. Level-2 multi-effect composition (`State` + `Amb`) in BOTH handler orderings:
 *      - Backtracking (local) state (`Amb` outer, `State` inner)
 *      - Global (shared) state (`State` outer, `Amb` inner)
 *      without monad transformers — outer effects are lifted automatically via `CPS.lift`.
 *   4. Level-3 three-effect tower (`Emit` + `State` + `Amb`) with automatic 1- and 2-level lifting.
 */
object EffectsTests:

  // ===========================================================================
  // 1. Level-1 Algebraic Effect Primitives & Handlers
  // ===========================================================================

  // --- Reader ---
  private def ask[E, R]: CPS[E => R, E] =
    shift(k => env => k(env)(env))

  private def handleReader[E, R](env: E)(body: => CPS[E => R, R]): R =
    reset[E => R, E => R] {
      val r = body
      (_: E) => r
    }(env)

  // --- Emit / Writer ---
  private def emit[O, R](o: O): CPS[(List[O], R), Unit] =
    shift(k => { val (os, r) = k(()); (o :: os, r) })

  private def handleEmit[O, R](body: => CPS[(List[O], R), R]): (List[O], R) =
    reset[(List[O], R), (List[O], R)] {
      val r = body
      (Nil, r)
    }

  // --- State ---
  private def get[S, R]: CPS[S => (S, R), S] =
    shift(k => s => k(s)(s))

  private def put[S, R](s: S): CPS[S => (S, R), Unit] =
    shift(k => _ => k(())(s))

  private def modify[S, R](f: S => S): CPS[S => (S, R), Unit] =
    val s = get[S, R]
    put[S, R](f(s))

  private def handleState[S, R](init: S)(body: => CPS[S => (S, R), R]): (S, R) =
    reset[S => (S, R), S => (S, R)] {
      val r = body
      (s: S) => (s, r)
    }(init)

  // --- Fail / Abort ---
  private def fail[E, R, A](err: E): CPS[Either[E, R], A] =
    shift(_ => Left(err))

  private def handleFail[E, R](body: => CPS[Either[E, R], R]): Either[E, R] =
    reset[Either[E, R], Either[E, R]] {
      Right(body)
    }

  // --- Nondeterminism (Amb) ---
  private def choose[R, A](xs: List[A]): CPS[List[R], A] =
    shift(k => xs.flatMap(k))

  private def guard[R](cond: Boolean): CPS[List[R], Unit] =
    if cond then () else shift(_ => Nil)

  private def handleAmb[R](body: => CPS[List[R], R]): List[R] =
    reset[List[R], List[R]] {
      List(body)
    }

  // ===========================================================================
  // 2. Resumable Exceptions: Deep vs. Shallow Handlers
  // ===========================================================================

  private enum ParseEff[+R]:
    case Done(value: R)
    case BadInt(raw: String, resume: Int => ParseEff[R])

  private def onBadInt[R](raw: String): CPS[ParseEff[R], Int] =
    shift(k => ParseEff.BadInt(raw, k))

  private def parseIntEff[R](s: String): CPS[ParseEff[R], Int] =
    s.toIntOption match
      case Some(n) => n
      case None    => onBadInt(s)

  private def sumParsed[R](inputs: List[String]): CPS[ParseEff[R], Int] =
    var acc = 0
    var rem = inputs
    while rem.nonEmpty do
      acc += parseIntEff(rem.head)
      rem = rem.tail
    acc

  /** Deep handler: resumes EVERY `BadInt` with `default`. */
  private def handleDeepDefault[R](default: Int)(body: => CPS[ParseEff[R], R]): R =
    def run(step: ParseEff[R]): R = step match
      case ParseEff.Done(r)      => r
      case ParseEff.BadInt(_, k) => run(k(default))
    run(reset[ParseEff[R], ParseEff[R]] { ParseEff.Done(body) })

  /** Deep handler: aborts on the first `BadInt` returning `Left(raw)`. */
  private def handleDeepAbort[R](body: => CPS[ParseEff[R], R]): Either[String, R] =
    reset[ParseEff[R], ParseEff[R]] { ParseEff.Done(body) } match
      case ParseEff.Done(r)      => Right(r)
      case ParseEff.BadInt(s, _) => Left(s)

  /** Shallow handler: recovers ONLY the first `BadInt` with `firstDefault`,
   *  then switches to an aborting handler for any subsequent `BadInt`.
   */
  private def handleShallowFirstOnly[R](firstDefault: Int)(body: => CPS[ParseEff[R], R]): Either[String, R] =
    reset[ParseEff[R], ParseEff[R]] { ParseEff.Done(body) } match
      case ParseEff.Done(r) => Right(r)
      case ParseEff.BadInt(_, k) =>
        k(firstDefault) match
          case ParseEff.Done(r)       => Right(r)
          case ParseEff.BadInt(s2, _) => Left(s2)

  // ===========================================================================
  // 3. Level-2 Multi-Effect Composition via CPS Hierarchy (No Monad Transformers!)
  // ===========================================================================

  // --- Level-1 Amb parameterized over an arbitrary outer effect `R2` ---
  private def chooseL1[R2, R, A](xs: List[A]): CPS[CPS[R2, List[R]], A] =
    shift[CPS[R2, List[R]], A] { k =>
      def go(rem: List[A]): CPS[R2, List[R]] = rem match
        case Nil => Nil
        case h :: t =>
          val rs1 = k(h)
          val rs2 = go(t)
          rs1 ++ rs2
      go(xs)
    }

  private def guardL1[R2, R](cond: Boolean): CPS[CPS[R2, List[R]], Unit] =
    if cond then () else shift[CPS[R2, List[R]], Unit](_ => shiftUnit(Nil))

  // --- Level-1 State parameterized over an arbitrary outer effect `R2` ---
  private type StFn[R2, S, R] = S => CPS[R2, (S, R)]

  private def getL1[R2, S, R]: CPS[CPS[R2, StFn[R2, S, R]], S] =
    shift[CPS[R2, StFn[R2, S, R]], S] { k =>
      shiftUnit[R2, StFn[R2, S, R]] { (s: S) =>
        val fn = k(s)
        fn(s)
      }
    }

  private def putL1[R2, S, R](sNew: S): CPS[CPS[R2, StFn[R2, S, R]], Unit] =
    shift[CPS[R2, StFn[R2, S, R]], Unit] { k =>
      shiftUnit[R2, StFn[R2, S, R]] { (_: S) =>
        val fn = k(())
        fn(sNew)
      }
    }

  // ===========================================================================
  // 4. Level-3 Three-Effect Tower: Emit (L3) + State (L2) + Amb (L1)
  // ===========================================================================

  private def chooseL1OverL2[R3, R2, R, A](xs: List[A]): CPS3[R3, R2, List[R], A] =
    shift[CPS2[R3, R2, List[R]], A] { k =>
      def go(rem: List[A]): CPS2[R3, R2, List[R]] = rem match
        case Nil => Nil
        case h :: t =>
          val rs1 = k(h)
          val rs2 = go(t)
          rs1 ++ rs2
      go(xs)
    }

  private def guardL1OverL2[R3, R2, R](cond: Boolean): CPS3[R3, R2, List[R], Unit] =
    if cond then () else shift[CPS2[R3, R2, List[R]], Unit](_ => shiftUnit(Nil))

  def runAll(check: [A] => (String, A, A) => Unit): Unit =

    // -------------------------------------------------------------------------
    // 1. Level-1 handlers
    // -------------------------------------------------------------------------
    val rReader = handleReader(10) {
      val a = ask
      val b = ask
      a * 3 + b + 2
    }
    check("Effect Reader: ask", rReader, 42)

    val rEmit = handleEmit[String, Int] {
      emit("start")
      var i = 1
      var sum = 0
      while i <= 3 do
        emit(s"step-$i")
        sum += i * 10
        i += 1
      emit("done")
      sum
    }
    check("Effect Emit + while loop", rEmit, (List("start", "step-1", "step-2", "step-3", "done"), 60))

    val rState = handleState[Int, Int](1) {
      var n = 5
      while n > 0 do
        val cur = n
        modify[Int, Int](_ * cur)
        n -= 1
      get
    }
    check("Effect State + while loop (5!)", rState, (120, 120))

    val rFailOk = handleFail[String, Int] {
      val a = 20
      val b = 22
      a + b
    }
    val rFailErr = handleFail[String, Int] {
      val a = 20
      val b: Int = fail("boom")
      a + b
    }
    check("Effect Fail: success and short-circuit abort", (rFailOk, rFailErr), (Right(42), Left("boom")))

    val rAmb = handleAmb[(Int, Int)] {
      val x = choose(List(1, 2, 3))
      val y = choose(List(10, 20, 30))
      guard(x + y == 22 || x + y == 31)
      (x, y)
    }
    check("Effect Amb: choose + guard", rAmb, List((1, 30), (2, 20)))

    // -------------------------------------------------------------------------
    // 2. Resumable Exceptions: Deep vs. Shallow handlers
    // -------------------------------------------------------------------------
    val inputs1 = List("10", "oops", "25")
    val inputs2 = List("10", "bad1", "bad2", "5")
    check("Effect Resumable (deep abort on 1 bad)", handleDeepAbort(sumParsed(inputs1)), Left("oops"))
    check("Effect Resumable (deep default=0 on 1 bad)", handleDeepDefault(0)(sumParsed(inputs1)), 35)
    check("Effect Resumable (deep default=100 on 2 bad)", handleDeepDefault(100)(sumParsed(inputs2)), 215)
    check("Effect Resumable (shallow recover-first on 1 bad => Right)", handleShallowFirstOnly(0)(sumParsed(inputs1)), Right(35))
    check("Effect Resumable (shallow recover-first on 2 bad => Left second)", handleShallowFirstOnly(0)(sumParsed(inputs2)), Left("bad2"))

    // -------------------------------------------------------------------------
    // 3. Level-2 Composition: State + Amb in BOTH handler orderings
    // -------------------------------------------------------------------------

    // Ordering A — Global State (`State` at Level 2 outer, `Amb` at Level 1 inner):
    // Mutations made in earlier branches (even pruned ones!) persist into later branches.
    type GlobalOut = Int => (Int, List[(Int, Int)])
    val rGlobalStateAmb: (Int, List[(Int, Int)]) =
      reset[GlobalOut, GlobalOut] {
        val rs: List[(Int, Int)] = reset[CPS[GlobalOut, List[(Int, Int)]], List[(Int, Int)]] {
          put[Int, List[(Int, Int)]](10)                  // Level-2 State op, lifted automatically!
          val x = chooseL1[GlobalOut, (Int, Int), Int](List(1, 2, 3))
          val s = get[Int, List[(Int, Int)]]              // Level-2 State op, lifted automatically!
          put[Int, List[(Int, Int)]](s + x)               // Persists across branches!
          guardL1[GlobalOut, (Int, Int)](x != 2)          // Prunes x == 2, yet s += 2 persists!
          val after = get[Int, List[(Int, Int)]]
          List((x, after))
        }
        (finalS: Int) => (finalS, rs)
      }(0)
    // Trace: init->10; x=1: s=11, emit (1,11); x=2: s=13, pruned; x=3: s=16, emit (3,16)
    check(
      "Effect Level-2 (Global State outside Amb): state persists across pruned branches",
      rGlobalStateAmb,
      (16, List((1, 11), (3, 16)))
    )

    // Ordering B — Backtracking (Local) State (`Amb` at Level 2 outer, `State` at Level 1 inner):
    // Each nondeterministic branch starts from the rolled-back state at the branch point!
    type LocalOut = List[(Int, Int)]
    val rLocalStateAmb: List[(Int, Int)] =
      reset[LocalOut, LocalOut] {
        val stFn =
          reset[CPS[LocalOut, StFn[LocalOut, Int, Int]], StFn[LocalOut, Int, Int]] {
            putL1[LocalOut, Int, Int](10)
            val x = choose[(Int, Int), Int](List(1, 2, 3)) // Level-2 Amb op, lifted automatically!
            val s = getL1[LocalOut, Int, Int]
            putL1[LocalOut, Int, Int](s + x)
            guard[(Int, Int)](x != 2)                      // Prunes x == 2 and rolls back its state!
            val after = getL1[LocalOut, Int, Int]
            val res = (x, after)
            (st: Int) => shiftUnit[LocalOut, (Int, Int)]((res._1, st))
          }
        val pair = stFn(0)
        List(pair)
      }
    // Trace: init->10; x=1: s=11 => (1,11); x=2: pruned; x=3: s rolled back to 10 => 13 => (3,13)
    check(
      "Effect Level-2 (Local Backtracking State inside Amb): state rolls back per branch",
      rLocalStateAmb,
      List((1, 11), (3, 13))
    )

    // -------------------------------------------------------------------------
    // 4. Level-3 Three-Effect Tower: Emit (L3) + State (L2) + Amb (L1)
    // -------------------------------------------------------------------------
    type L3Out = (List[String], (Int, List[Int]))
    type L2StFn = StFn[L3Out, Int, List[Int]]

    val rTower3: L3Out =
      reset[L3Out, L3Out] {                                         // Level 3: Emit
        val stFn =
          reset[CPS[L3Out, L2StFn], L2StFn] {                       // Level 2: State
            val results: List[Int] =
              reset[CPS2[L3Out, L2StFn, List[Int]], List[Int]] {    // Level 1: Amb
                emit[String, (Int, List[Int])]("begin")             // L3 op (lifted twice!)
                val x = chooseL1OverL2[L3Out, L2StFn, Int, Int](List(1, 2, 3))
                val c = getL1[L3Out, Int, List[Int]]                // L2 op (lifted once!)
                putL1[L3Out, Int, List[Int]](c + 1)
                emit[String, (Int, List[Int])](s"try-$x-visit-${c + 1}")
                guardL1OverL2[L3Out, L2StFn, Int](x % 2 == 1)
                List(x * 10)
              }
            (finalCount: Int) => shiftUnit[L3Out, (Int, List[Int])]((finalCount, results))
          }
        val stateAndRes = stFn(0)
        (Nil, stateAndRes)
      }
    check(
      "Effect Level-3 Tower (Emit + State + Amb): automatic 1- and 2-level lifting",
      rTower3,
      (List("begin", "try-1-visit-1", "try-2-visit-2", "try-3-visit-3"), (3, List(10, 30)))
    )
