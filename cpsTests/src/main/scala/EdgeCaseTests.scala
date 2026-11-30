package cpstests

import scala.collection.mutable.ListBuffer
import cps.*
import cpsseplib.SeparateLib

/** Tests covering:
 *   1. Zero-allocation `opaque type CPS[M, +A]` identity & `Escaped` nesting soundness
 *   2. By-name CPS parameters (`=> CPS[M, A]`) vs pure by-name parameters
 *   3. Pattern-match pure guards & pure-helper `return` inside `reset`
 *   4. Remaining CBV lifting shapes: curried calls, field assignment LHS,
 *      named/reordered args, string interpolation, `new` constructors
 *   5. Nested `try`/`catch`/`finally`, multi-shot & abort semantics
 *   6. Overloaded & polymorphic call-site inference (including `FunProto` cache promotion)
 *   7. Separate compilation & TASTy round-tripping against `cpsSeparateLib`
 */
object EdgeCaseTests:

  private val log = new ListBuffer[String]
  private def clearLog(): Unit = log.clear()
  private def takeLog(): List[String] =
    val res = log.toList
    log.clear()
    res

  private def eff[A](tag: String, x: A): A =
    log += tag
    x

  private def lazyCps(runIt: Boolean, comp: => CPS[Int, Int]): CPS[Int, Int] =
    if runIt then comp else 0

  private def lazyCpsPoly[M](runIt: Boolean, comp: => CPS[M, Int]): CPS[M, Int] =
    if runIt then comp else 0

  private def pureByName(runIt: Boolean, x: => Int): Int =
    if runIt then x else -1

  private final class CurriedBox(tag: String):
    def curried(a: Int)(b: Int, c: Int): Int = a * 100 + b * 10 + c

  private final class MutableBox(var value: Int)

  private final case class PairBox(first: Int, second: Int)

  private def ordered3(a: Int, b: Int, c: Int): Int = a * 100 + b * 10 + c
  private def ordered4(a: Int, b: Int, c: Int, d: Int): Int = a * 1000 + b * 100 + c * 10 + d

  // Overloaded methods for overload-resolution + FunProto caching stress tests
  private def pick(x: Int): String = s"int:$x"
  private def pick(x: String): String = s"str:$x"

  private def record(): String = "empty"
  private def record(x: Any): String = s"any:$x"

  private def combine(a: Int, b: Int, c: Int): String = s"ints:${a + b + c}"
  private def combine(a: String, b: String, c: String): String = s"strs:$a-$b-$c"

  def runAll(check: [A] => (String, A, A) => Unit): Unit =

    // =========================================================================
    // 1. Zero-allocation opaque `CPS[M, +A]` & `Escaped` nesting soundness
    // =========================================================================
    val rawObj = new String("zero-alloc-payload")
    val trivCps: CPS[Int, String] @uncps = reify(shiftUnit[Int, String](rawObj))
    check("zero-alloc: shiftUnit returns raw reference (no wrapper allocation)", trivCps.asInstanceOf[AnyRef] eq rawObj, true)
    check("zero-alloc: isTrivial == true on raw reference", trivCps.isTrivial, true)
    check("zero-alloc: getTrivial preserves exact reference", trivCps.getTrivial eq rawObj, true)

    val liftedTriv: CPS2[Int, String, String] @uncps = reify(lift[String, Int, String](trivCps))
    check("zero-alloc: lift on trivial CPS allocates zero wrappers", liftedTriv.asInstanceOf[AnyRef] eq rawObj, true)

    val mappedTriv: CPS[Int, String] @uncps = reify(trivCps.map(s => s))
    check("zero-alloc: map on trivial CPS stays zero-allocation", mappedTriv.asInstanceOf[AnyRef] eq rawObj, true)

    // `null` as a trivial CPS value
    val nullCps: CPS[Int, String] @uncps = reify(shiftUnit[Int, String](null))
    check("zero-alloc: null isTrivial == true", nullCps.isTrivial, true)
    check("zero-alloc: null run passes null to k", nullCps.run(s => if s == null then 99 else 0), 99)

    // Escaped bijection: shiftUnit wrapping a non-trivial Suspended CPS value
    val suspendedInner: CPS[Int, Int] @uncps = reify(shift[Int, Int](k => k(10) + 1))
    check("Escaped: inner shift is non-trivial", suspendedInner.isTrivial, false)
    val escapedOuter: CPS[String, CPS[Int, Int] @uncps] @uncps =
      reify(shiftUnit[String, CPS[Int, Int] @uncps](suspendedInner))
    check("Escaped: shiftUnit(suspended) isTrivial == true", escapedOuter.isTrivial, true)
    check("Escaped: getTrivial unwraps exact Suspended value", escapedOuter.getTrivial.run(_ * 2), 21)
    check(
      "Escaped: run passes Suspended value to k instead of executing it",
      escapedOuter.run(c => s"got:${c.run(_ * 3)}"),
      "got:31"
    )
    val escapedDouble: CPS[Boolean, CPS[String, CPS[Int, Int] @uncps] @uncps] @uncps =
      reify(shiftUnit(escapedOuter))
    check("Escaped: double-nested shiftUnit(shiftUnit(suspended)) isTrivial", escapedDouble.isTrivial, true)
    check(
      "Escaped: double-nested run preserves both layers",
      escapedDouble.run(mid => mid.isTrivial && mid.getTrivial.run(_ + 5) == 16),
      true
    )
    // Lift of an Escaped trivial value preserves exact value
    val liftedEscaped: CPS[CPS[String, Int], CPS[Int, Int] @uncps] @uncps =
      reify(lift[Int, String, CPS[Int, Int] @uncps](escapedOuter))
    check("Escaped: lift preserves Escaped trivial value", liftedEscaped.isTrivial && liftedEscaped.getTrivial.run(_ * 4) == 41, true)

    // 1,000,000-iteration zero-allocation CPS while loop (Appendix A fast path)
    val rMillion = reset[Int, Int] {
      var i = 0
      var sum = 0
      while i < 1000000 do
        if i == -1 then shift(k => k(())) // static CPS type, never dynamically fires
        sum += 1
        i += 1
      sum
    }
    check("zero-alloc while: 1,000,000 iterations on trivial fast path", rMillion, 1000000)

    // =========================================================================
    // 2. By-name CPS parameters (`=> CPS[M, A]`) vs pure by-name
    // =========================================================================
    clearLog()
    val rLazySkipped = reset[Int, Int] {
      lazyCps(false, {
        log += "should-not-run"
        shift(k => k(99))
      }) + 5
    }
    check("by-name CPS: skipped thunk does not execute shift", (rLazySkipped, takeLog()), (5, Nil))

    clearLog()
    val rLazyForced = reset[Int, Int] {
      lazyCps(true, {
        log += "forced"
        1 + shift(k => { log += "shifted"; k(40) })
      }) + 1
    }
    check("by-name CPS: forced thunk executes lazily", (rLazyForced, takeLog()), (42, List("forced", "shifted")))

    clearLog()
    val rLazyPoly = reset[List[Int], List[Int]] {
      val v = lazyCpsPoly(true, shift(k => k(10) ++ k(20)))
      List(v)
    }
    check("by-name CPS: polymorphic `=> CPS[M, Int]` works lazily", rLazyPoly, List(10, 20))

    val rPureByName = reset[Int, Int] {
      val a = shift(k => k(10))
      val b = pureByName(false, { log += "never"; 999 })
      val c = pureByName(true, a + 5)
      b + c
    }
    check("pure by-name arg inside reset (no shift inside thunk)", (rPureByName, takeLog()), (14, Nil))

    // =========================================================================
    // 3. Pattern-match pure guard & pure helper `return` inside `reset`
    // =========================================================================
    val rPureGuard = reset[Int, Int] {
      (5: Int) match
        case x if x > 3 => shift(k => k(x * 10))
        case x          => x
    }
    check("pattern match: pure guard with CPS case body", rPureGuard, 50)

    def pureHelperWithReturn(x: Int): Int =
      if x == 0 then return 100
      x * 2

    val rHelperReturn = reset[Int, Int] {
      val a = shift(k => k(pureHelperWithReturn(0)))
      val b = shift(k => k(pureHelperWithReturn(5)))
      a + b
    }
    check("pure helper with `return` called inside reset", rHelperReturn, 110)

    // =========================================================================
    // 4. Remaining CBV lifting shapes
    // =========================================================================
    // Curried application: receiver AND first param list lifted before second param list shift
    clearLog()
    val rCurried = reset[Int, Int] {
      val res = eff("obj", new CurriedBox("b")).curried(eff("arg1", 1))(
        eff("arg2", 2),
        shift(k => { log += "shift3"; k(3) })
      )
      res
    }
    check("CBV curried call: receiver + param list 1 + param list 2 order", (rCurried, takeLog()), (123, List("obj", "arg1", "arg2", "shift3")))

    // Field assignment LHS: `getBox().value = eff + shift`
    clearLog()
    val box = new MutableBox(0)
    val rAssign = reset[Int, Int] {
      eff("getBox", box).value = eff("rhs1", 10) + shift(k => { log += "rhsShift"; k(32) })
      box.value
    }
    check("CBV field assignment: LHS qualifier evaluated before RHS shift", (rAssign, takeLog()), (42, List("getBox", "rhs1", "rhsShift")))

    // Named / reordered arguments (single bind)
    clearLog()
    val rNamed1 = reset[Int, Int] {
      ordered3(
        c = eff("c", 1),
        b = shift(k => { log += "b"; k(2) }),
        a = eff("a", 3)
      )
    }
    check("CBV named/reordered args (1 shift)", (rNamed1, takeLog()), (321, List("c", "b", "a")))

    // Named / reordered arguments (multiple binds interleaved with effects)
    clearLog()
    val rNamed2 = reset[Int, Int] {
      ordered4(
        d = eff("d", 1),
        c = shift(k => { log += "c"; k(2) }),
        b = eff("b", 3),
        a = shift(k => { log += "a"; k(4) })
      )
    }
    check("CBV named/reordered args (2 shifts interleaved)", (rNamed2, takeLog()), (4321, List("d", "c", "b", "a")))

    // String interpolation CBV order
    clearLog()
    val rInterp = reset[String, String] {
      s"${eff("s1", 1)}-${shift(k => { log += "s2"; k(2) })}-${eff("s3", 3)}"
    }
    check("CBV string interpolation", (rInterp, takeLog()), ("1-2-3", List("s1", "s2", "s3")))

    // Constructor call CBV order
    clearLog()
    val rNew = reset[PairBox, PairBox] {
      new PairBox(eff("p1", 10), shift(k => { log += "p2"; k(20) }))
    }
    check("CBV constructor call `new PairBox(eff, shift)`", (rNew, takeLog()), (PairBox(10, 20), List("p1", "p2")))

    // =========================================================================
    // 5. Nested `try`/`catch`/`finally` + multi-shot & abort semantics
    // =========================================================================
    val rNestedOuterThrow =
      try
        reset[Int, Int] {
          val v =
            try
              try shift(k => k(10))
              catch case _: RuntimeException => 100
            catch case _: RuntimeException => 200
          throw new RuntimeException(s"escaped-$v")
        }
        "unexpected"
      catch
        case e: RuntimeException => e.getMessage
    check("nested try/catch: outer continuation throw bypasses BOTH inner catches", rNestedOuterThrow, "escaped-10")

    val rNestedMidThrow = reset[Int, Int] {
      try
        val v =
          try shift(k => k(7))
          catch case _: RuntimeException => 100
        if v == 7 then throw new RuntimeException("mid")
        v
      catch case e: RuntimeException => if e.getMessage == "mid" then 77 else -1
    }
    check("nested try/catch: throw between inner and outer try caught by outer only", rNestedMidThrow, 77)

    clearLog()
    val rMultiShotFinally = reset[Int, Int] {
      val v =
        try
          val x = shift(k => k(1) + k(2))
          log += s"body-$x"
          x * 10
        finally
          log += "fin"
      log += s"after-$v"
      v
    }
    check(
      "try/finally multi-shot: finally runs once per resumption",
      (rMultiShotFinally, takeLog()),
      (30, List("body-1", "fin", "after-10", "body-2", "fin", "after-20"))
    )

    clearLog()
    val rAbortFinally = reset[Int, Int] {
      val v =
        try
          log += "before-abort"
          shift[Int, Int](_ => -1)
        finally
          log += "fin"
      v + 1
    }
    check("try/finally abort: suspended/discarded continuation does not run finally", (rAbortFinally, takeLog()), (-1, List("before-abort")))

    // =========================================================================
    // 6. Overloaded & polymorphic call-site inference (FunProto cache promotion)
    // =========================================================================
    val rOverInt = reset[String, String] {
      pick(shift(k => k(42)))
    }
    check("overload inference: pick(Int) from unannotated shift(k => k(42))", rOverInt, "int:42")

    val rOverStr = reset[String, String] {
      pick(shift(k => k("hi")))
    }
    check("overload inference: pick(String) from unannotated shift(k => k(\"hi\"))", rOverStr, "str:hi")

    clearLog()
    val rOverAnyCbv = reset[String, String] {
      record(eff("pre", 10) + shift(k => { log += "sh"; k(32) }))
    }
    check("overload FunProto cache + CBV: record(eff + shift)", (rOverAnyCbv, takeLog()), ("any:42", List("pre", "sh")))

    clearLog()
    val rOverMulti = reset[String, String] {
      combine(
        shift(k => { log += "a"; k(1) }),
        eff("b", 2),
        shift(k => { log += "c"; k(3) })
      )
    }
    check("overload multi-arg + CBV: combine(shift, eff, shift)", (rOverMulti, takeLog()), ("ints:6", List("a", "b", "c")))

    clearLog()
    val rOverMultiStr = reset[String, String] {
      combine(
        eff("a", "x"),
        shift(k => { log += "b"; k("y") }),
        shift(k => { log += "c"; k("z") })
      )
    }
    check("overload multi-arg String: combine(eff, shift, shift)", (rOverMultiStr, takeLog()), ("strs:x-y-z", List("a", "b", "c")))

    val rPolyList = reset[List[Int], List[Int]] {
      List(shift(k => k(1)), shift(k => k(2)), shift(k => k(3)))
    }
    check("polymorphic stdlib: List(shift, shift, shift)", rPolyList, List(1, 2, 3))

    val rPolyOpt = reset[Option[Int], Option[Int]] {
      Option(shift(k => k(42)))
    }
    check("polymorphic stdlib: Option(shift)", rPolyOpt, Some(42))

    clearLog()
    val rPolyVec = reset[Vector[Int], Vector[Int]] {
      Vector(eff("v1", 1), shift(k => { log += "v2"; k(2) }), eff("v3", 3))
    }
    check("polymorphic stdlib + CBV: Vector(eff, shift, eff)", (rPolyVec, takeLog()), (Vector(1, 2, 3), List("v1", "v2", "v3")))

    val rPolyId = reset[Int, Int] {
      identity(shift(k => k(7))) * 6
    }
    check("polymorphic stdlib: identity(shift)", rPolyId, 42)

    // =========================================================================
    // 7. Separate compilation & TASTy round-tripping (`cpsSeparateLib`)
    // =========================================================================
    val rSepUnannot = reset {
      SeparateLib.unannotatedAdd(5) + 1
    }
    check("separate compilation: unannotated inferred CPS method", rSepUnannot, 31)

    val rSepPoly = reset {
      SeparateLib.polySelect(true, 10, 20) + SeparateLib.polySelect(false, 1, 2)
    }
    check("separate compilation: polymorphic polySelect", rSepPoly, 12)

    val rSepReified = SeparateLib.reifiedInc(9).run(_ + 5)
    check("separate compilation: @uncps reified value", rSepReified, 125)

    val rSepLvl2 = reset {
      reset {
        SeparateLib.level2Step(3)
      }
    }
    check("separate compilation: Level-2 CPS2 across TASTy", rSepLvl2, 1045)

    val rSepLvl3 = reset {
      reset {
        reset {
          SeparateLib.level3Step(10)
        }
      }
    }
    check("separate compilation: Level-3 CPS3 across TASTy", rSepLvl3, 116)

    clearLog()
    val rSepByName = reset[Int, Int] {
      val a = SeparateLib.lazyUnless(true, { log += "skipped"; shift(k => k(99)) }, 10)
      val b = SeparateLib.lazyUnless(false, { log += "used"; shift(k => k(32)) }, 0)
      a + b
    }
    check("separate compilation: by-name CPS across TASTy", (rSepByName, takeLog()), (42, List("used")))

    val rSepWhile = reset[List[Int], List[Int]] {
      SeparateLib.emitUpTo(4)
      Nil
    }
    check("separate compilation: CPS while loop across TASTy", rSepWhile, List(1, 2, 3, 4))

    val rSepTryOk = reset { SeparateLib.safeDivCps(20, 4) }
    val rSepTryErr = reset { SeparateLib.safeDivCps(20, 0) }
    check("separate compilation: CPS try/catch across TASTy", (rSepTryOk, rSepTryErr), (5, -1))

    // =========================================================================
    // 8. Infix `A cps M` syntactic sugar
    // =========================================================================
    def infixCompose[M, A, B, C](f: A => B cps M, g: B => C cps M): A => C cps M =
      a => g(f(a))

    def infixUnion(flag: Boolean): Int | String cps String =
      if flag then shift(k => k(42)) else shift(k => k("ok"))

    def infixLvl3(x: Int): Int cps (Int cps (Int cps Int)) =
      val a = shift[Int cps (Int cps Int), Int](k1 => k1(x + 1))
      val b = shift[Int cps Int, Int](k2 => k2(a + 2))
      val c = shift[Int, Int](k3 => k3(b + 3) + 100)
      c

    def infixByName[M](runIt: Boolean, comp: => Int cps M): Int cps M =
      if runIt then comp else 0

    val rInfixCompose = reset[Int, Int] {
      val fg = infixCompose[Int, Int, Int, Int](
        x => shift(k => k(x + 5)),
        y => shift(k => k(y * 2))
      )
      fg(10)
    }
    check("infix `A cps M`: higher-order compose `A => B cps M`", rInfixCompose, 30)

    val rInfixUnion = reset[String, String] {
      val a = infixUnion(true)
      val b = infixUnion(false)
      s"$a-$b"
    }
    check("infix `A cps M`: union precedence `Int | String cps String`", rInfixUnion, "42-ok")

    val rInfixLvl3 = reset { reset { reset { infixLvl3(10) } } }
    check("infix `A cps M`: Level-3 `Int cps (Int cps (Int cps Int))`", rInfixLvl3, 116)

    val rInfixReified: (Int cps Int) @uncps = reify(shift[Int, Int](k => k(20) + 2))
    check("infix `A cps M`: reified `(Int cps Int) @uncps`", rInfixReified.run(_ * 2), 42)

    val rInfixByName = reset[List[Int], List[Int]] {
      val v = infixByName(true, shift(k => k(1) ++ k(2)))
      List(v * 10)
    }
    check("infix `A cps M`: polymorphic by-name `=> Int cps M`", rInfixByName, List(10, 20))

    val rSepInfix1 = reset { SeparateLib.infixAdd(3) + 2 }
    check("infix `A cps M`: separate compilation Level 1", rSepInfix1, 42)

    val rSepInfix2 = reset { reset { SeparateLib.infixLevel2(4) } }
    check("infix `A cps M`: separate compilation Level 2 `Int cps (Int cps Int)`", rSepInfix2, 118)
