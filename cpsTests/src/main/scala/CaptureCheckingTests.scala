package cpstests

import language.experimental.captureChecking
import language.experimental.separationChecking
import scala.caps.*
import scala.caps.unsafe.untrackedCaptures
import scala.collection.mutable.ListBuffer
import cps.*

/** Examples and tests combining Selective CPS with Scala 3 Capture Checking
 *  (`captureChecking`) and Separation Checking (`separationChecking`):
 *
 *  1. Direct-jump abortive continuations (`Jump` / `withJump`) — zero CPS closures,
 *     compiled directly to jumps (`boundary.break`), statically non-escaping.
 *  2. Stack-allocated non-escaping multi-shot continuations (`LocalCont` / `shiftLocal`) —
 *     LIFO stack-slot reuse verified at runtime (`allocatedSlots`, `reuses`, `currentDepth == 0`).
 *  3. One-shot (affine) + non-escaping continuations (`OneShotCont` / `shiftOneShot`
 *     with `@consume`) — statically prevents both escape AND double resumption:
 *     used for Reverse-Mode Automatic Differentiation and one-shot algebraic effects!
 *  4. Scoped `Arena` resources used safely across `shift`, `while`, `if`, helper
 *     methods returning `(A cps M)^{arena}`, and locally run `reify`.
 *  5. Contrast: escaping pure coroutine (`Step.Yield`) vs non-escaping `shiftLocal`.
 */
object CaptureCheckingTests:

  // ---------------------------------------------------------------------------
  // 1. Direct-jump abortive continuations (`Jump` / `withJump`)
  // ---------------------------------------------------------------------------

  /** Early-exit list product compiled directly to a jump (zero CPS closures). */
  def fastProd(xs: List[Int], trace: ListBuffer[Int]): Int =
    withJump[Int] { exit =>
      def loop(rem: List[Int]): Int = rem match
        case Nil    => 1
        case 0 :: _ => exit.abort(0)
        case h :: t =>
          trace += h
          h * loop(t)
      loop(xs)
    }

  enum Tree[+A]:
    case Leaf(value: A)
    case Branch(left: Tree[A], right: Tree[A])

  /** Short-circuiting tree search passing a non-escaping `Jump` down recursion. */
  def findPath(tree: Tree[Int], target: Int): Option[List[String]] =
    withJump[Option[List[String]]] { found =>
      def search(t: Tree[Int], path: List[String]): Unit = t match
        case Tree.Leaf(v) =>
          if v == target then found.abort(Some(path.reverse))
        case Tree.Branch(l, r) =>
          search(l, "L" :: path)
          search(r, "R" :: path)
      search(tree, Nil)
      None
    }

  /** Interop: `withJump` outside `reset` + `shiftLocal`; jumping out of a
   *  suspended continuation unwinds cleanly and reclaims all stack slots.
   */
  def jumpOutOfShiftLocal(threshold: Int): Int =
    withJump[Int] { exit =>
      reset[Int, Int] {
        val x = shiftLocal[Int, Int](k => k(5) + k(10))
        if x > threshold then exit.abort(x * 100)
        x + 1
      }
    }

  // ---------------------------------------------------------------------------
  // 2. Stack-allocated non-escaping multi-shot continuations (`shiftLocal`)
  // ---------------------------------------------------------------------------

  /** Higher-order helper whose function parameter does not escape:
   *  accepts a closure capturing `LocalCont` cleanly!
   */
  def applyTwice(f: Int => Int): Int = f(f(0))

  def localHigherOrder(): Int =
    reset[Int, Int] {
      val x = shiftLocal[Int, Int] { k =>
        applyTwice(a => k(a + 1))
      }
      x + 10
    }

  /** Multi-shot nondeterministic search using stack-allocated `LocalCont`. */
  def chooseLocal[A](xs: List[A]): A cps List[(Int, Int)] =
    shiftLocal[List[(Int, Int)], A] { k =>
      xs.flatMap(a => k(a))
    }

  def pairsSummingTo(target: Int): List[(Int, Int)] =
    reset[List[(Int, Int)], List[(Int, Int)]] {
      val x = chooseLocal(List(1, 2, 3, 4))
      val y = chooseLocal(List(3, 4, 5, 6))
      if x + y == target then List((x, y)) else Nil
    }

  /** 100 sequential `reset` blocks with `shiftLocal`: O(1) stack slot reused 99 times! */
  def sequentialLocalResets(n: Int): Int =
    var acc = 0
    var i = 1
    while i <= n do
      acc += reset[Int, Int] {
        val v = shiftLocal[Int, Int](k => k(i))
        v
      }
      i += 1
    acc

  /** Level-2 CPS tower using `shiftLocal` under capture checking! */
  def level2LocalTower(): Int =
    reset[Int, Int] {
      val outer = reset[Int cps Int, Int] {
        val a = shiftLocal[Int cps Int, Int](k1 => k1(10))
        val b = shiftLocal[Int, Int](k2 => k2(20) + k2(30))
        a + b
      }
      outer + 1
    }

  // ---------------------------------------------------------------------------
  // 3. One-shot (affine) + non-escaping continuations (`shiftOneShot`)
  // ---------------------------------------------------------------------------

  /** Reverse-mode Automatic Differentiation with `shiftOneShot`:
   *  Capture + Separation checking statically proves every AD continuation is
   *  BOTH non-escaping (stack-allocated) AND invoked at most once (no cloning!).
   */
  final class Num(val v: Double, var d: Double)

  def addAD(x: Num, y: Num): Num cps Unit =
    shiftOneShot[Unit, Num] { k =>
      val z = new Num(x.v + y.v, 0.0)
      k.resume(z)
      x.d += z.d
      y.d += z.d
    }

  def mulAD(x: Num, y: Num): Num cps Unit =
    shiftOneShot[Unit, Num] { k =>
      val z = new Num(x.v * y.v, 0.0)
      k.resume(z)
      x.d += y.v * z.d
      y.d += x.v * z.d
    }

  /** Differentiate f(x, y) = x * y + x * x + 3 * y at (xv, yv). */
  def gradPoly(xv: Double, yv: Double): (Double, Double, Double) =
    val x = new Num(xv, 0.0)
    val y = new Num(yv, 0.0)
    val c3 = new Num(3.0, 0.0)
    var outVal = 0.0
    reset[Unit, Unit] {
      val t1 = mulAD(x, y)
      val t2 = mulAD(x, x)
      val t3 = mulAD(c3, y)
      val s1 = addAD(t1, t2)
      val res = addAD(s1, t3)
      outVal = res.v
      res.d = 1.0
    }
    (outVal, x.d, y.d)

  /** One-shot algebraic effect handler (Ask + Abort) using `shiftOneShot`:
   *  1-shot resume for `ask`, 0-shot abort for `abortErr` (both valid affine uses!).
   */
  def askOneShot(env: Int): Int cps Either[String, Int] =
    shiftOneShot[Either[String, Int], Int](k => k.resume(env))

  def abortOneShot(msg: String): Nothing cps Either[String, Int] =
    shiftOneShot[Either[String, Int], Nothing](_ => Left(msg))

  def oneShotEffectProgram(env: Int, failEarly: Boolean): Either[String, Int] =
    reset[Either[String, Int], Either[String, Int]] {
      val a = askOneShot(env)
      val b = if failEarly then abortOneShot("stopped") else askOneShot(env * 2)
      Right(a + b)
    }

  /** Sequential loop of `n` `shiftOneShot` calls: O(1) stack slot reused `n - 1` times! */
  def sequentialOneShotShifts(n: Int): Int =
    reset[Int, Int] {
      var acc = 0
      var i = 1
      while i <= n do
        val v = shiftOneShot[Int, Int](k => k.resume(i))
        acc += v
        i += 1
      acc
    }

  // ---------------------------------------------------------------------------
  // 4. Scoped `Arena` resources across `shift` / `while` / `if` / `reify`
  // ---------------------------------------------------------------------------

  /** A scoped allocation arena that asserts liveness on every operation.
   *  Extends `caps.Sharable` (reusable within its dynamic scope, non-escaping).
   */
  final class Arena private[CaptureCheckingTests] () extends caps.Sharable:
    @untrackedCaptures private var total: Int = 0
    @untrackedCaptures private var closed: Boolean = false

    def alloc(n: Int): Int =
      if closed then throw new IllegalStateException("Arena already closed!")
      total += n
      total

    def sum: Int =
      if closed then throw new IllegalStateException("Arena already closed!")
      total

    private[CaptureCheckingTests] def close(): Unit =
      closed = true

  def withArena[R](body: Arena => R): R =
    val arena = new Arena()
    try body(arena)
    finally arena.close()

  /** Helper returning a capture-tracked `(Int cps Int)^{arena}` computation. */
  def allocShift(arena: Arena, n: Int): (Int cps Int)^{arena} =
    val x = shiftLocal[Int, Int](k => k(arena.alloc(n)))
    x + arena.alloc(1)

  def arenaHelperExample(): Int =
    withArena { arena =>
      reset[Int, Int] {
        val a = allocShift(arena, 10) // alloc(10)->10, alloc(1)->11 => 21
        val b = allocShift(arena, 20) // alloc(20)->31, alloc(1)->32 => 63
        a + b                         // 84
      }
    }

  def arenaWhileAndIf(flag: Boolean): Int =
    withArena { arena =>
      reset[Int, Int] {
        var i = 0
        while i < 3 do
          val _ = shiftOneShot[Int, Int](k => k.resume(arena.alloc(10)))
          i += 1
        val bonus =
          if flag then arena.alloc(5)
          else shiftLocal[Int, Int](k => k(arena.alloc(1)))
        bonus + arena.sum
      }
    }

  /** Reifying a `(Int cps Int)^{arena}` computation and running it INSIDE `withArena`
   *  succeeds (whereas returning it past `withArena` is statically rejected!).
   */
  def arenaLocalReify(): Int =
    withArena { arena =>
      val delayed: (Int cps Int)^{arena} = reify {
        val x = shiftLocal[Int, Int](k => k(arena.alloc(7)))
        x + arena.alloc(3)
      }
      reset[Int, Int](delayed)
    }

  // ---------------------------------------------------------------------------
  // 5. Contrast: pure escaping coroutine (first-class heap continuation)
  // ---------------------------------------------------------------------------

  enum Step:
    case Done(result: Int)
    case Yield(value: Int, next: () -> Step)

  /** Only valid for pure computations with no captured scoped capabilities:
   *  exposes `k` as a pure function `A -> M` so it can escape into `Step.Yield`.
   */
  def shiftPureEscaping[M, A](f: (A -> M) -> M): A cps M =
    CPS.shift[M, A](rawK => f(rawK.asInstanceOf[A -> M]))

  def pureCoroutine(): Step =
    reset[Step, Step] {
      val a = shiftPureEscaping[Step, Int](k => Step.Yield(10, () => k(1)))
      val b = shiftPureEscaping[Step, Int](k => Step.Yield(20, () => k(2)))
      Step.Done(a + b)
    }

  def drainCoroutine(s: Step): (List[Int], Int) = s match
    case Step.Done(r)       => (Nil, r)
    case Step.Yield(v, nxt) =>
      val (vs, r) = drainCoroutine(nxt())
      (v :: vs, r)

  // ---------------------------------------------------------------------------
  // Runner
  // ---------------------------------------------------------------------------

  def runAll(check: [A] => (String, A, A) => Unit): Unit =
    // 1. Direct-jump abortive continuations
    val trace1 = ListBuffer.empty[Int]
    check("cc: withJump fastProd early abort on 0", fastProd(List(2, 3, 0, 4, 5), trace1), 0)
    check("cc: withJump fastProd skipped elements after 0", trace1.toList, List(2, 3))

    val trace2 = ListBuffer.empty[Int]
    check("cc: withJump fastProd no 0", fastProd(List(2, 3, 4), trace2), 24)

    val tree = Tree.Branch(
      Tree.Branch(Tree.Leaf(1), Tree.Leaf(2)),
      Tree.Branch(Tree.Leaf(3), Tree.Leaf(4))
    )
    check("cc: withJump tree search found", findPath(tree, 3), Some(List("R", "L")))
    check("cc: withJump tree search missing", findPath(tree, 9), None)

    LocalContStack.resetStats()
    check("cc: withJump aborting out of shiftLocal", jumpOutOfShiftLocal(8), 1000)
    check("cc: LocalContStack depth is 0 after Jump unwind", LocalContStack.stats.currentDepth, 0)
    check("cc: withJump no abort inside shiftLocal", jumpOutOfShiftLocal(20), 17)
    check("cc: LocalContStack depth is 0 after normal return", LocalContStack.stats.currentDepth, 0)

    // 2. Stack-allocated non-escaping multi-shot continuations (`shiftLocal`)
    LocalContStack.resetStats()
    check("cc: shiftLocal higher-order applyTwice", localHigherOrder(), 22)
    check("cc: shiftLocal applyTwice stack depth 0", LocalContStack.stats.currentDepth, 0)

    LocalContStack.resetStats()
    val pairs = pairsSummingTo(7)
    val pairsStats = LocalContStack.stats
    check("cc: shiftLocal nondet pairs summing to 7", pairs, List((1, 6), (2, 5), (3, 4), (4, 3)))
    check("cc: shiftLocal nondet maxDepth == 2 (LIFO nesting)", pairsStats.maxDepth, 2)
    check("cc: shiftLocal nondet allocatedSlots == 2", pairsStats.allocatedSlots, 2)
    check("cc: shiftLocal nondet reused inner slot 3 times", pairsStats.reuses, 3)
    check("cc: shiftLocal nondet currentDepth == 0", pairsStats.currentDepth, 0)

    LocalContStack.resetStats()
    val seqSum = sequentialLocalResets(100)
    val seqStats = LocalContStack.stats
    check("cc: 100 sequential shiftLocal resets sum", seqSum, 5050)
    check("cc: 100 sequential shiftLocal allocated only 1 slot", seqStats.allocatedSlots, 1)
    check("cc: 100 sequential shiftLocal reused slot 99 times", seqStats.reuses, 99)
    check("cc: 100 sequential shiftLocal currentDepth == 0", seqStats.currentDepth, 0)

    check("cc: Level-2 CPS tower with shiftLocal", level2LocalTower(), 72)

    // 3. One-shot (affine) + non-escaping continuations (`shiftOneShot`)
    //    Because `@consume` guarantees `k` cannot be used after `resume`, the
    //    slot is reclaimed *before* `k(a)` runs -> O(1) slot even across chained shifts!
    OneShotContStack.resetStats()
    val (fv, dfdx, dfdy) = gradPoly(2.0, 5.0)
    val adStats = OneShotContStack.stats
    check("cc: shiftOneShot reverse-mode AD value", fv, 29.0)
    check("cc: shiftOneShot reverse-mode AD df/dx", dfdx, 9.0)
    check("cc: shiftOneShot reverse-mode AD df/dy", dfdy, 5.0)
    check("cc: shiftOneShot AD currentDepth == 0", adStats.currentDepth, 0)
    check("cc: shiftOneShot AD O(1) slot (allocated == 1, reused 4 times)", (adStats.allocatedSlots, adStats.reuses), (1, 4))

    OneShotContStack.resetStats()
    check("cc: shiftOneShot Ask/Abort normal (1-shot)", oneShotEffectProgram(10, false), Right(30))
    check("cc: shiftOneShot Ask/Abort early abort (0-shot)", oneShotEffectProgram(10, true), Left("stopped"))
    check("cc: shiftOneShot Ask/Abort currentDepth == 0", OneShotContStack.stats.currentDepth, 0)

    OneShotContStack.resetStats()
    val seqOneShotSum = sequentialOneShotShifts(50)
    val seqOneShotStats = OneShotContStack.stats
    check("cc: 50 sequential shiftOneShot sum", seqOneShotSum, 1275)
    check("cc: 50 sequential shiftOneShot allocated only 1 slot", seqOneShotStats.allocatedSlots, 1)
    check("cc: 50 sequential shiftOneShot reused slot 49 times", seqOneShotStats.reuses, 49)
    check("cc: 50 sequential shiftOneShot currentDepth == 0", seqOneShotStats.currentDepth, 0)

    // 4. Scoped Arena across shift / while / if / reify
    check("cc: scoped Arena with (Int cps Int)^{arena} helper", arenaHelperExample(), 84)
    check("cc: scoped Arena across while + if (then)", arenaWhileAndIf(true), 70)
    check("cc: scoped Arena across while + if (else shiftLocal)", arenaWhileAndIf(false), 62)
    check("cc: scoped Arena with local reify", arenaLocalReify(), 17)

    // 5. Contrast: pure escaping coroutine
    check("cc: pure escaping coroutine Step.Yield", drainCoroutine(pureCoroutine()), (List(10, 20), 3))
