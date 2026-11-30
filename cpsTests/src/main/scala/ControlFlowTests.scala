package cpstests

import scala.collection.mutable.ListBuffer
import cps.*

/** Tests for `while` loops (including the Deprecating Observers Appendix A
 *  `isTrivial` tail-call optimization) and `try` / `catch` / `finally`
 *  inside delimited continuations.
 */
object ControlFlowTests:

  private final class CustomErr(msg: String) extends RuntimeException(msg)
  private final class OtherErr(msg: String) extends RuntimeException(msg)

  def runAll(check: [A] => (String, A, A) => Unit): Unit =
    // =========================================================================
    // Part 1: `while` loops + Appendix A `isTrivial` tail-call optimization
    // =========================================================================

    // 1.1 Basic CPS `while` loop yielding values into a List
    val whileGen: List[Int] = reset {
      var i = 1
      while i <= 5 do
        val cur = i
        i += 1
        shift[List[Int], Unit](k => cur :: k(()))
      Nil
    }
    check("while: imperative generator yielding 1..5", whileGen, List(1, 2, 3, 4, 5))

    // 1.2 Appendix A stack-safety test: 200,000 iterations with NO dynamic CPS op
    //     Would immediately StackOverflowError (~3-5k frames) without `isTrivial`!
    val bigNoShift: Long = reset {
      var i = 0L
      var sum = 0L
      while i < 200000L do
        if i < 0L then shift[Long, Unit](k => k(())) // statically CPS, never taken dynamically
        sum += i
        i += 1L
      sum
    }
    check("while Appendix A: 200k iterations without dynamic shift (O(1) stack)",
      bigNoShift, 200000L * 199999L / 2L)

    // 1.3 Appendix A stack-safety test: 200,000 iterations with 1 dynamic shift in the middle!
    var midSnapshot = -1L
    val bigOneShift: Long = reset {
      var i = 0L
      var sum = 0L
      while i < 200000L do
        if i == 100000L then
          shift[Long, Unit] { k =>
            midSnapshot = sum
            k(())
          }
        sum += i
        i += 1L
      sum
    }
    check("while Appendix A: 200k iterations with 1 mid-loop shift (mid snapshot)",
      midSnapshot, 100000L * 99999L / 2L)
    check("while Appendix A: 200k iterations with 1 mid-loop shift (final sum)",
      bigOneShift, 200000L * 199999L / 2L)

    // 1.4 Early abort out of a `while` loop via `shift`
    var lastSeen = 0
    val whileAbort: Int = reset {
      var i = 0
      while i < 100 do
        lastSeen = i
        if i == 7 then shift(_ => 777)
        i += 1
      -1
    }
    check("while: shift early abort returns 777", whileAbort, 777)
    check("while: shift early abort stops loop at 7", lastSeen, 7)

    // 1.5 CPS in `while` condition (pure body)
    var condStep = 0
    val condLog = new ListBuffer[Int]
    val whileCpsCond: Int = reset {
      def nextCond(): CPS[Int, Boolean] = shift { k =>
        condStep += 1
        k(condStep <= 4)
      }
      while nextCond() do
        condLog += condStep
      condStep
    }
    check("while: CPS condition runs body 4 times", condLog.toList, List(1, 2, 3, 4))
    check("while: CPS condition final step", whileCpsCond, 5)

    // 1.6 Both `cond` and `body` in CPS (including Level-2 `while` loop!)
    val whileLvl2: Int = reset {
      val inner = reset[CPS[Int, Int], Int] {
        var i = 0
        var acc = 0
        while i < 5 do
          val stepVal =
            if i == 3 then shift[Int, Int](k2 => k2(100) + 1000) // shift_2 inside Level-2 while!
            else shift[CPS[Int, Int], Int](k1 => k1(i))          // shift_1 inside Level-2 while!
          acc += stepVal
          i += 1
        acc
      }
      inner * 2
    }
    // acc = 0 + 1 + 2 + 100 + 4 = 107; inner * 2 = 214; + 1000 = 1214
    check("while: Level-2 while loop mixing shift_1 and lifted shift_2", whileLvl2, 1214)

    // 1.7 Cooperative scheduler coroutines using imperative `while` loops!
    val sched = new Icfp2009Tests.Scheduler
    val coroLog = new ListBuffer[String]
    sched.spawn {
      var i = 1
      while i <= 3 do
        coroLog += s"X$i"
        sched.yieldNow()
        i += 1
    }
    sched.spawn {
      var j = 1
      while j <= 3 do
        coroLog += s"Y$j"
        sched.yieldNow()
        j += 1
    }
    sched.runAll()
    check("while: cooperative coroutines with while + yieldNow",
      coroLog.toList, List("X1", "Y1", "X2", "Y2", "X3", "Y3"))

    // =========================================================================
    // Part 2: `try` / `catch` / `finally` inside CPS
    // =========================================================================

    // 2.1 Throw AFTER `shift` inside `try`, caught by pure `catch`
    val tryAfterShift: Int = reset {
      1 + (try
        val x = shift(k => k(10))
        if x > 5 then throw new CustomErr("boom")
        x
      catch
        case e: CustomErr => 41
      )
    }
    check("try/catch: throw after shift inside try caught by pure handler", tryAfterShift, 42)

    // 2.2 Throw BEFORE `shift` inside `try`, caught by CPS `catch`
    val tryBeforeShift: Int = reset {
      try
        throw new CustomErr("early")
        shift(k => k(10))
      catch
        case _: CustomErr => shift(k => k(55) + 5)
    }
    check("try/catch: throw before shift caught by CPS handler", tryBeforeShift, 60)

    // 2.3 Throw AFTER `shift` inside `try`, caught by CPS `catch`
    val tryBothShift: Int = reset {
      10 + (try
        val a = shift(k => k(7))
        if a == 7 then throw new CustomErr("seven")
        a
      catch
        case _: CustomErr => shift(k => k(20) * 2)
      )
    }
    // outer k(20) = 10 + 20 = 30; * 2 = 60
    check("try/catch: shift in try + throw + shift in catch", tryBothShift, 60)

    // 2.4 CRITICAL: exception thrown in OUTER continuation AFTER `try` exits
    //     MUST NOT be caught by `try`'s `catch` block!
    var caughtOuter = ""
    try
      reset[Int, Int] {
        val x =
          try shift(k => k(10))
          catch case _: CustomErr => 999
        throw new CustomErr(s"after-try-$x")
      }
    catch
      case e: CustomErr => caughtOuter = e.getMessage
    check("try/catch: outer continuation throw bypasses inner catch", caughtOuter, "after-try-10")

    // 2.5 Unmatched exception propagates out of inner `try/catch` to outer `try/catch`
    val nestedTry: Int = reset {
      try
        try
          val x = shift(k => k(3))
          throw new OtherErr(s"other-$x")
        catch
          case _: CustomErr => -1
      catch
        case e: OtherErr => shift(k => k(e.getMessage.length))
    }
    check("try/catch: unmatched exception propagates to outer CPS try/catch", nestedTry, "other-3".length)

    // 2.6 `try` / `finally` runs finalizer on normal exit (after shift) and NOT twice if outer throws!
    val finLog = new ListBuffer[String]
    val tryFinOk: Int = reset {
      val v =
        try
          finLog += "enter"
          val a = shift(k => k(21))
          finLog += s"mid-$a"
          a * 2
        finally
          finLog += "finally"
      finLog += s"after-$v"
      v
    }
    check("try/finally: normal exit result", tryFinOk, 42)
    check("try/finally: normal exit order", finLog.toList, List("enter", "mid-21", "finally", "after-42"))

    // 2.7 `try` / `finally` when outer continuation throws -> finally runs ONCE (NOT twice!)
    val finLog2 = new ListBuffer[String]
    var finOuterMsg = ""
    try
      reset[Int, Int] {
        val v =
          try
            finLog2 += "body"
            shift(k => k(5))
          finally
            finLog2 += "fin"
        throw new CustomErr(s"outer-$v")
      }
    catch
      case e: CustomErr => finOuterMsg = e.getMessage
    check("try/finally: outer throw propagates cleanly", finOuterMsg, "outer-5")
    check("try/finally: finally runs exactly once (not re-run on outer throw)", finLog2.toList, List("body", "fin"))

    // 2.8 `try` / `finally` runs finalizer on exception inside body AND rethrows
    val finLog3 = new ListBuffer[String]
    var finThrowMsg = ""
    try
      reset[Int, Int] {
        try
          val a = shift(k => k(9))
          finLog3 += s"before-throw-$a"
          throw new CustomErr("inside")
        finally
          finLog3 += "cleanup"
      }
    catch
      case e: CustomErr => finThrowMsg = e.getMessage
    check("try/finally: exception rethrown after cleanup", finThrowMsg, "inside")
    check("try/finally: cleanup ran on body throw", finLog3.toList, List("before-throw-9", "cleanup"))

    // 2.9 Coroutine with `try` / `finally` across `yieldNow()`:
    //     finalizer MUST run when coroutine exits the `try`, NOT when it suspends!
    val resSched = new Icfp2009Tests.Scheduler
    val resLog = new ListBuffer[String]
    resSched.spawn {
      try
        resLog += "open"
        resSched.yieldNow()
        resLog += "use"
      finally
        resLog += "close"
    }
    resSched.spawn {
      resLog += "other-task"
    }
    resSched.runAll()
    check("try/finally: coroutine does not close resource while suspended",
      resLog.toList, List("open", "other-task", "use", "close"))

    // 2.10 CPS `shift` inside `finally` block itself!
    val finShift: List[String] = reset {
      val x =
        try
          shift[List[String], String](k => "try" :: k("ok"))
        finally
          shift[List[String], Unit](k => "fin" :: k(()))
      List(s"done:$x")
    }
    check("try/finally: shift inside finally block", finShift, List("try", "fin", "done:ok"))
