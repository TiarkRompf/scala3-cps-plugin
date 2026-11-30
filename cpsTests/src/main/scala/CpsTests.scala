package cpstests

import scala.collection.mutable.ListBuffer
import cps.*

object CpsTests:

  // -------------------------------------------------------------------------
  // Helpers & assertion harness
  // -------------------------------------------------------------------------

  private val logBuf = new ListBuffer[String]

  private def resetLog(): Unit = logBuf.clear()
  private def takeLog(): List[String] =
    val res = logBuf.toList
    logBuf.clear()
    res

  private def trace[A](tag: String, x: A): A =
    logBuf += tag
    x

  private def bing(x: Int): Int cps Int =
    shiftUnit(trace(s"bing($x)", x))

  private def bingLog(tag: String, x: Int): Int cps Int =
    shiftUnit(trace(tag, x))

  private def bingBool(tag: String, b: Boolean): Boolean cps Boolean =
    shiftUnit(trace(tag, b))

  private def polyBing[M](x: Int): Int cps M =
    shiftUnit(trace(s"pbing($x)", x))

  private var passed = 0
  private var failed = 0

  private def check[A](name: String, actual: A, expected: A): Unit =
    if actual == expected then
      passed += 1
      println(s"[PASS] $name => $actual")
    else
      failed += 1
      println(s"[FAIL] $name: expected $expected, got $actual")

  // -------------------------------------------------------------------------
  // 1. Ported test-cps1 & test-cps2 (including unannotated defs & test3)
  // -------------------------------------------------------------------------

  def test1() =
    bing(10)
    bing(20)
    bing(30)

  def test2() =
    trace("A", ())
    1 + bing(10) + bing(20)
    val z = bing(30)
    bing(40)
    trace("B", ())
    z

  def test3() = 1 + bing(50)

  // -------------------------------------------------------------------------
  // 2. Direct-style tail under expected `A cps M`
  // -------------------------------------------------------------------------

  def makeAdder(): (Int => Int) cps Int =
    val n = bing(10)
    x => x + n

  // -------------------------------------------------------------------------
  // 3. Polymorphic answer type & tower depth (System F)
  // -------------------------------------------------------------------------

  def select[M](b: Boolean, x: Int, y: Int): Int cps M =
    shift[M, Int](k => if b then k(x) else k(y))

  class Adder(base: Int):
    def add(y: Int): Int = base + y

  def mkAdder(base: Int): Adder = new Adder(base)

  def add4(a: Int, b: Int, c: Int, d: Int): Int =
    a * 1000 + b * 100 + c * 10 + d

  // -------------------------------------------------------------------------
  // 4. Stress-test helpers: overloads, recursion, HOFs, generators, composeCps
  // -------------------------------------------------------------------------

  def over(x: Int): Int = x + 1
  def over(x: String): Int = x.length

  def sumCps(xs: List[Int]): Int cps Int = xs match
    case Nil    => 0
    case h :: t => shift[Int, Int](k => k(h)) + sumCps(t)

  def prodCps(xs: List[Int]): Int cps Int = xs match
    case Nil    => 1
    case 0 :: _ => shift[Int, Int](_ => 0)
    case h :: t => trace(s"mul($h)", h) * prodCps(t)

  def twice(f: Int => Int cps Int, x: Int) = f(f(x))

  def yieldVal(x: Int): Unit cps List[Int] =
    shift[List[Int], Unit](k => x :: k(()))

  def emitRange(n: Int): Unit cps List[Int] =
    if n <= 0 then ()
    else
      yieldVal(n)
      emitRange(n - 1)

  def composeCps[M, A, B, C](f: A => B cps M, g: B => C cps M): A => C cps M =
    (a: A) => g(f(a))

  // -------------------------------------------------------------------------
  // Main test runner
  // -------------------------------------------------------------------------

  def main(args: Array[String]): Unit =
    // 1. Ported test-cps1 / test-cps2 / test3
    resetLog()
    val r1 = reify(test1()).run(x => x)
    check("test1 result", r1, 30)
    check("test1 log", takeLog(), List("bing(10)", "bing(20)", "bing(30)"))

    resetLog()
    val r2 = reify(test2()).run(x => x)
    check("test2 result", r2, 30)
    check("test2 log", takeLog(), List("A", "bing(10)", "bing(20)", "bing(30)", "bing(40)", "B"))

    resetLog()
    val r3 = reify(test3()).run(x => x)
    check("test3 result (1 + bing(50))", r3, 51)
    check("test3 log", takeLog(), List("bing(50)"))

    // Polymorphic bing inside reset
    resetLog()
    val rPoly = reset {
      polyBing(1) + polyBing(2) + polyBing(3)
    }
    check("polyBing inside reset", rPoly, 6)
    check("polyBing log", takeLog(), List("pbing(1)", "pbing(2)", "pbing(3)"))

    // 2. Exact left-to-right CBV evaluation order
    resetLog()
    val rCbv1 = reset {
      trace("a", 1) + bingLog("b", 10) + trace("c", 2) + bingLog("d", 20)
    }
    check("CBV chain result", rCbv1, 33)
    check("CBV chain order", takeLog(), List("a", "b", "c", "d"))

    resetLog()
    val rCbv2 = reset {
      add4(trace("1", 1), bingLog("2", 2), trace("3", 3), bingLog("4", 4))
    }
    check("CBV multi-arg result", rCbv2, 1234)
    check("CBV multi-arg order", takeLog(), List("1", "2", "3", "4"))

    resetLog()
    val rCbv3 = reset {
      mkAdder(trace("recv", 100)).add(bingLog("arg", 23))
    }
    check("CBV receiver result", rCbv3, 123)
    check("CBV receiver order", takeLog(), List("recv", "arg"))

    var mut = 1
    val rMut = reset {
      mut + { mut = 10; bing(5) }
    }
    check("CBV mutable var snapshot", rMut, 6)

    // 3. Classic delimited continuations (shift / reset)
    val rPure = reset(42)
    check("pure reset(42)", rPure, 42)

    val rAbort = reset {
      1 + shift[Int, Int](_ => 42) + 100
    }
    check("shift abort", rAbort, 42)

    val rDouble = reset {
      1 + shift[Int, Int](k => k(k(10)))
    }
    check("shift double k", rDouble, 12)

    val rNondet = reset {
      val a = shift[Int, Int](k => k(1) + k(10))
      val b = shift[Int, Int](k => k(2) + k(20))
      a + b
    }
    check("shift nondeterminism", rNondet, 66)

    // 4. Inner unannotated closures (each call gets its own continuation)
    val rInner1 = reset {
      val f = (x: Int) => shift[Int, Int](k => k(k(x)))
      1 + f(10) + f(20)
    }
    check("inner unannotated lambda (tail shift)", rInner1, 106)

    val rInner2 = reset {
      val g = (x: Int) => 1 + shift[Int, Int](k => k(k(x)))
      g(10)
    }
    check("inner unannotated lambda (non-tail shift)", rInner2, 12)

    val rPureClosure = reset {
      val inc = (x: Int) => x + 1
      val y = shift[Int, Int](k => k(10) + 100)
      inc(y)
    }
    check("pure inner closure inside CPS", rPureClosure, 111)

    // 5. Control flow: if/else, incomplete if, match, short-circuit && / ||
    resetLog()
    val rIfTrue = reset {
      if true then bingLog("then", 10) else bingLog("else", 20)
    }
    check("if true result", rIfTrue, 10)
    check("if true skips else", takeLog(), List("then"))

    resetLog()
    val rIfMixed = reset {
      1 + (if false then bingLog("then", 10) else 20)
    }
    check("non-tail mixed if result", rIfMixed, 21)
    check("non-tail mixed if skips untaken", takeLog(), Nil)

    resetLog()
    val rIfIncomp = reset {
      if false then bingLog("skipped", 1)
      if true then bingLog("taken", 2)
      99
    }
    check("incomplete if result", rIfIncomp, 99)
    check("incomplete if log", takeLog(), List("taken"))

    def matchTest(n: Int): Int = reset {
      1 + (n match
        case 0 => bingLog("zero", 10)
        case 1 => 20
        case x => bingLog("other", x * 3)
      )
    }
    resetLog()
    check("match case 0", matchTest(0), 11)
    check("match case 0 log", takeLog(), List("zero"))
    check("match case 1 (pure)", matchTest(1), 21)
    check("match case 1 log", takeLog(), Nil)
    check("match case 5", matchTest(5), 16)
    check("match case 5 log", takeLog(), List("other"))

    resetLog()
    val rAndFalse = reset { false && bingBool("rhs", true) }
    check("short-circuit && false", rAndFalse, false)
    check("short-circuit && false skips rhs", takeLog(), Nil)

    resetLog()
    val rAndTrue = reset { true && bingBool("rhs", true) }
    check("short-circuit && true", rAndTrue, true)
    check("short-circuit && true runs rhs", takeLog(), List("rhs"))

    resetLog()
    val rOrTrue = reset { true || bingBool("rhs", false) }
    check("short-circuit || true", rOrTrue, true)
    check("short-circuit || true skips rhs", takeLog(), Nil)

    // 6. Direct-style tail under expected CPS[M, A]
    resetLog()
    val rAdder = reset {
      val fn = makeAdder()
      fn(5)
    }
    check("direct-style lambda tail under CPS", rAdder, 15)

    // 7. First-class reify, ==, .toString
    resetLog()
    val delayed = reify {
      val a = shift[Int, Int](k => k(trace("delayed", 10)))
      trace("after", a + 1)
    }
    check("reify delays execution", takeLog(), Nil)
    check("reify runs when invoked", delayed.run(x => x), 11)
    check("reify log after run", takeLog(), List("delayed", "after"))

    val rEq = reset {
      val ok = bing(10) == 10
      if ok then 1 else 0
    }
    check("unwrap before ==", rEq, 1)

    val rToStr = reset[String, String] {
      val s = shift[String, Int](k => k(42)).toString
      "val=" + s
    }
    check("unwrap before .toString", rToStr, "val=42")

    // 8. Full CPS Hierarchy: Level 2 & Level 3
    val rLvl2Shift1Abort = reset {
      val x = reset {
        val a = shift[Int cps Int, Int](k => k(10))
        val b = shift[Int cps Int, Int](_ => shiftUnit(99))
        a + b
      }
      x * 2
    }
    check("Level-2 shift_1 abort (only inner reset)", rLvl2Shift1Abort, 198)

    val rLvl2Shift2Abort = reset {
      val x = reset {
        val a = shift[Int cps Int, Int](k => k(10))
        val b = shift[Int, Int](_ => 99)
        a + b
      }
      x * 2
    }
    check("Level-2 shift_2 abort (both resets)", rLvl2Shift2Abort, 99)

    val rLvl2Shift2Capture = reset {
      val x = reset {
        val a = shift[Int cps Int, Int](k => k(10))
        val b = shift[Int, Int](k2 => k2(20) + 1000)
        a + b
      }
      x * 2
    }
    check("Level-2 shift_2 capture across inner reset", rLvl2Shift2Capture, 1060)

    val rLvl2DirectShiftBody = reset {
      val x = reset {
        val a = shift[Int cps Int, Int](k1 => k1(10) + k1(20))
        a + 1
      }
      x * 2
    }
    check("Level-2 direct-style shift_1 body (k1(10) + k1(20))", rLvl2DirectShiftBody, 64)

    val rLvl2DistinctAns = reset {
      val x = reset {
        val a = shift[Int cps String, Int](k => k(10))
        val b = shift[String, Int](k2 => "[" + k2(20) + "]")
        a + b
      }
      s"res=$x"
    }
    check("Level-2 distinct answer types (R1=Int, R2=String)", rLvl2DistinctAns, "[res=30]")

    val rLvl3 = reset {
      val r2 = reset {
        val r1 = reset {
          val a = shift[Int cps (Int cps Int), Int](k1 => k1(1)) // Level 3 (shift_1)
          val b = shift[Int cps Int, Int](k2 => k2(10))          // Level 2 (shift_2, 1-step lift)
          val c = shift[Int, Int](k3 => k3(100) + 10000)         // Level 1 (shift_3, 2-step lift)
          a + b + c
        }
        r1 * 2
      }
      r2 + 5
    }
    check("Level-3 tower (shift_1 + shift_2 + shift_3)", rLvl3, (1 + 10 + 100) * 2 + 5 + 10000)

    // 9. Polymorphic answer type & tower depth (`select[M]`)
    val rPolyLvl1 = reset {
      1 + select[Int](true, 10, 20)
    }
    check("polymorphic select[Int] at Level 1", rPolyLvl1, 11)

    val rPolyLvl2 = reset {
      val r = reset {
        val a = select[Int cps Int](true, 10, 20)
        val b = shift[Int, Int](k2 => k2(a) + 100)
        b + 1
      }
      r * 2
    }
    check("polymorphic select[Int cps Int] at Level 2", rPolyLvl2, 122)

    val rPolyLvl2Str = reset {
      val r = reset {
        val a = select[Int cps String](false, 10, 20)
        val b = shift[String, Int](k2 => "{" + k2(a) + "}")
        b + 5
      }
      s"v=$r"
    }
    check("polymorphic select[Int cps String] at Level 2", rPolyLvl2Str, "{v=25}")

    // 10. Stress tests: shadowing, overloads, recursion, HOFs, local defs,
    //     Nothing abort, generators, composeCps, shift in cond / scrutinee
    val rShadow = reset {
      val x = 1
      val y = {
        val x = shift[Int, Int](k => k(10))
        x + 2
      }
      x + y
    }
    check("nested block shadowing with shift", rShadow, 13)

    val rOver = reset {
      over(bing(10)) + over(shift[Int, String](k => k("hello")))
    }
    check("overloaded method with CPS arguments", rOver, 16)

    val rSum = reset { sumCps(List(1, 2, 3, 4)) }
    check("recursive sumCps", rSum, 10)

    resetLog()
    val rProd = reset { prodCps(List(2, 3, 0, 5, 7)) }
    check("recursive prodCps early abort", rProd, 0)
    check("recursive prodCps skips elements after 0", takeLog(), List("mul(2)", "mul(3)"))

    val rTwice = reset { twice(x => shift[Int, Int](k => k(x + 1)), 10) }
    check("unannotated HOF twice(f, x) = f(f(x))", rTwice, 12)

    val rLocalDef = reset {
      val base = shift[Int, Int](k => k(100))
      def addBase(y: Int) = base + shift[Int, Int](k => k(y * 2))
      addBase(5) + addBase(10)
    }
    check("local def capturing shift-bound val", rLocalDef, 230)

    val rNothing = reset {
      val x: Int = if true then shift[Int, Nothing](_ => 99) else 10
      x + 1
    }
    check("Nothing-typed abort shift in branch", rNothing, 99)

    val rGen = reset {
      emitRange(4)
      Nil: List[Int]
    }
    check("generator emitRange(4)", rGen, List(4, 3, 2, 1))

    val rComposeLvl1 = reset {
      val fg = composeCps[Int, Int, Int, Int](
        x => shift[Int, Int](k => k(x + 1)),
        y => shift[Int, Int](k => k(y * 3))
      )
      fg(10)
    }
    check("polymorphic composeCps at Level 1", rComposeLvl1, 33)

    val rComposeLvl2 = reset {
      val r = reset {
        val fg = composeCps[Int cps Int, Int, Int, Int](
          x => shift[Int cps Int, Int](k => k(x + 1)),
          y => shift[Int, Int](k2 => k2(y * 3) + 1000)
        )
        fg(10)
      }
      r * 2
    }
    check("polymorphic composeCps at Level 2 with lifted shift_2", rComposeLvl2, 1066)

    val rCondShift = reset {
      if shift[Int, Boolean](k => k(true) + k(false)) then 10 else 20
    }
    check("shift in if condition", rCondShift, 30)

    val rScrutShift = reset {
      shift[Int, Option[Int]](k => k(Some(10)) + k(None)) match
        case Some(v) => v + 1
        case None    => 100
    }
    check("shift in match scrutinee", rScrutShift, 111)

    val rTypedMatch = reset {
      val x: Int = (0: Int) match
        case 0 => shift(k => k(10))
        case _ => 20
      x + 5
    }
    check("typed val = match with CPS branch (no bogus cast)", rTypedMatch, 15)

    // 11. Minimal / zero type-annotation inference tests
    InferenceTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 12. ICFP 2009 examples & Danvy-Filinski hierarchy code motion
    Icfp2009Tests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 13. Reverse-mode AD ("Shift/Reset the Ultimate Backpropagator") + Level-2 2nd derivatives
    BackpropTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 14. `while` loops (Appendix A tail-call fast path) & `try`/`catch`/`finally`
    ControlFlowTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 15. Guannan Wei-style CPS symbolic execution & abstract definitional interpreters
    SymExecTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 16. Zero-alloc opaque CPS, by-name, guards, return, CBV, overloads & separate compilation
    EdgeCaseTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 17. Algebraic Effects & Handlers (deep, shallow, Level-2 & Level-3 composition)
    EffectsTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 18. Probabilistic Programming (Exact Enumeration, Importance Sampling, SMC Particle Filter)
    PplTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    // 19. Capture Checking & Separation Checking (direct jumps, stack-allocated & one-shot continuations)
    CaptureCheckingTests.runAll([A] => (name: String, actual: A, expected: A) => check(name, actual, expected))

    println(s"\nSummary: $passed passed, $failed failed.")
    if failed > 0 then sys.exit(1)
