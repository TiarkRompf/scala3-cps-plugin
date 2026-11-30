package cpsnegtests

import java.nio.file.{Files, Path}
import dotty.tools.dotc.Driver
import dotty.tools.dotc.reporting.StoreReporter

/** Automated negative test suite: compiles ill-typed CPS programs using the
 *  real Scala 3 compiler with `-Xplugin` and `-Ycheck:all`, asserting that
 *  every case fails typechecking cleanly (no crash) with the expected error.
 */
object NegativeTests:

  final case class NegCase(
      name: String,
      code: String,
      expectedErrorSubstrings: List[String]
  )

  private val cases: List[NegCase] = List(
    NegCase(
      name = "unhandled shift in Int-returning def",
      code = """
        |import cps.*
        |object Neg1:
        |  def bad(): Int = 1 + shift[Int, Int](k => k(10))
      """.stripMargin,
      expectedErrorSubstrings = List("Found:    cps.CPS[Int, Int]", "Required: Int")
    ),
    NegCase(
      name = "unhandled shift in Unit-returning def (no silent Unit discard)",
      code = """
        |import cps.*
        |object Neg2:
        |  def bad(): Unit =
        |    shift[Int, Int](k => k(10))
        |    ()
      """.stripMargin,
      expectedErrorSubstrings = List("Unhandled CPS computation")
    ),
    NegCase(
      name = "unhandled shift in if branch of non-CPS def",
      code = """
        |import cps.*
        |object Neg3:
        |  def bad(b: Boolean): Int =
        |    if b then shift[Int, Int](k => k(10)) else 20
      """.stripMargin,
      expectedErrorSubstrings = List("Found:    cps.CPS[Int, Int]", "Required: Int")
    ),
    NegCase(
      name = "unhandled shift in match case of non-CPS def",
      code = """
        |import cps.*
        |object Neg4:
        |  def bad(n: Int): Int = n match
        |    case 0 => shift[Int, Int](k => k(10))
        |    case _ => 20
      """.stripMargin,
      expectedErrorSubstrings = List("Found:    cps.CPS[Int, Int]", "Required: Int")
    ),
    NegCase(
      name = "incompatible answer types in sequence (Int vs String)",
      code = """
        |import cps.*
        |object Neg5:
        |  def bad(): Int = reset[Int, Int] {
        |    val a = shift[Int, Int](k => k(1))
        |    val b = shift[String, Int](_ => "oops")
        |    a + b
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "incompatible answer types across if branches",
      code = """
        |import cps.*
        |object Neg6:
        |  def bad(b: Boolean) =
        |    if b then shift[Int, Int](k => k(1))
        |    else shift[String, Int](_ => "oops")
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "incompatible answer types across match cases",
      code = """
        |import cps.*
        |object Neg7:
        |  def bad(n: Int) = n match
        |    case 0 => shift[Int, Int](k => k(1))
        |    case _ => shift[String, Int](_ => "oops")
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "answer type mismatch at reset boundary (M=String, R=Int)",
      code = """
        |import cps.*
        |object Neg8:
        |  def bad() = reset {
        |    val a = shift[String, Int](_ => "oops")
        |    a + 1
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Resettable[String, Int]")
    ),
    NegCase(
      name = "wrong value type returned by shift (String where Int required)",
      code = """
        |import cps.*
        |object Neg9:
        |  def inc(x: Int): Int = x + 1
        |  def bad(): Int = reset[Int, Int] {
        |    inc(shift[Int, String](k => k("hi")))
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("String", "Required: Int")
    ),
    NegCase(
      name = "closure cannot leak CPS into pure function type Int => Int (abs_cannot_capture_cont)",
      code = """
        |import cps.*
        |object Neg10:
        |  def bad(): Int = reset[Int, Int] {
        |    val f: Int => Int = (x: Int) => shift[Int, Int](k => k(x))
        |    f(10)
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Found:    cps.CPS[Int, Int]", "Required: Int")
    ),
    NegCase(
      name = "Level-2 shift rejected inside Level-1 reset[Int, Int]",
      code = """
        |import cps.*
        |object Neg11:
        |  def bad(): Int = reset[Int, Int] {
        |    val a = shift[Int cps Int, Int](k => k(10))
        |    a + 1
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Required: cps.CPS[Int, Int]")
    ),
    NegCase(
      name = "incompatible Level-2 answer types (Int cps String vs Int cps Int)",
      code = """
        |import cps.*
        |object Neg12:
        |  def bad() = reset {
        |    val x = reset {
        |      val a = shift[Int cps String, Int](k => k(10))
        |      val b = shift[Int cps Int, Int](k => k(20))
        |      a + b
        |    }
        |    x
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "reify (@uncps) value does not silently unwrap to Int",
      code = """
        |import cps.*
        |object Neg13:
        |  def inc(x: Int): Int = x + 1
        |  def bad(): Int = reset[Int, Int] {
        |    inc(reify(shift[Int, Int](k => k(10))))
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Required: Int")
    ),
    NegCase(
      name = "CPS value escaped inside shift body with mismatched answer type",
      code = """
        |import cps.*
        |object Neg14:
        |  def bad(): Int = reset[Int, Int] {
        |    val a = shift[Int, Int](k => "not-an-int")
        |    a + 1
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Required: Int")
    ),
    NegCase(
      name = "unhandled shift inside while loop body in Unit-returning def",
      code = """
        |import cps.*
        |object Neg15:
        |  def bad(): Unit =
        |    var i = 0
        |    while i < 3 do
        |      shift[Int, Unit](k => k(()))
        |      i += 1
      """.stripMargin,
      expectedErrorSubstrings = List("Unhandled CPS computation")
    ),
    NegCase(
      name = "unhandled shift inside while condition in Unit-returning def",
      code = """
        |import cps.*
        |object Neg16:
        |  def bad(): Unit =
        |    while shift[Int, Boolean](k => k(false)) do ()
      """.stripMargin,
      expectedErrorSubstrings = List("Unhandled CPS computation")
    ),
    NegCase(
      name = "incompatible answer types between while condition and body",
      code = """
        |import cps.*
        |object Neg17:
        |  def bad() =
        |    while shift[Int, Boolean](k => k(true)) do
        |      shift[String, Unit](k => k(()))
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "unhandled shift inside try/catch in Int-returning def",
      code = """
        |import cps.*
        |object Neg18:
        |  def bad(): Int =
        |    try shift[Int, Int](k => k(10))
        |    catch case _: RuntimeException => 20
      """.stripMargin,
      expectedErrorSubstrings = List("Found:    cps.CPS[Int, Int]", "Required: Int")
    ),
    NegCase(
      name = "incompatible answer types between try body and catch handler",
      code = """
        |import cps.*
        |object Neg19:
        |  def bad() =
        |    try shift[Int, Int](k => k(10))
        |    catch case _: RuntimeException => shift[String, Int](_ => "oops")
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "incompatible answer types between try body and finally block",
      code = """
        |import cps.*
        |object Neg20:
        |  def bad() =
        |    try shift[Int, Int](k => k(10))
        |    finally shift[String, Unit](_ => "oops")
      """.stripMargin,
      expectedErrorSubstrings = List("Incompatible CPS answer types")
    ),
    NegCase(
      name = "bare tail shift in Unit-returning def (no silent Unit discard)",
      code = """
        |import cps.*
        |object Neg21:
        |  def bad(): Unit = shift[Int, Unit](k => k(()))
      """.stripMargin,
      expectedErrorSubstrings = List("Unhandled CPS computation")
    ),
    NegCase(
      name = "unhandled shift in Unit-returning closure (no silent Unit discard)",
      code = """
        |import cps.*
        |object Neg22:
        |  def bad(): Int = reset[Int, Int] {
        |    val f: Int => Unit = _ => shift[Int, Unit](k => k(()))
        |    f(1)
        |    0
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("Unhandled CPS computation")
    ),
    NegCase(
      name = "shift escaping pure by-name parameter `=> Int`",
      code = """
        |import cps.*
        |object Neg23:
        |  def pureByName(x: => Int): Int = x
        |  def bad(): Int = reset[Int, Int] {
        |    pureByName(shift[Int, Int](k => k(10)))
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("cannot escape a pure by-name argument")
    ),
    NegCase(
      name = "shift escaping stdlib Option.getOrElse by-name parameter",
      code = """
        |import cps.*
        |object Neg24:
        |  def bad(): Int = reset[Int, Int] {
        |    Option(1).getOrElse(shift[Int, Int](k => k(10)))
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("cannot escape a pure by-name argument")
    ),
    NegCase(
      name = "shift inside pattern match guard rejected",
      code = """
        |import cps.*
        |object Neg25:
        |  def bad(n: Int): Int = reset[Int, Int] {
        |    n match
        |      case x if shift[Int, Boolean](k => k(true)) => x
        |      case _ => 0
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("not supported inside pattern match guards")
    ),
    NegCase(
      name = "early return inside reset block rejected",
      code = """
        |import cps.*
        |object Neg26:
        |  def bad(b: Boolean): Int = reset[Int, Int] {
        |    if b then return 0
        |    shift[Int, Int](k => k(10))
        |  }
      """.stripMargin,
      expectedErrorSubstrings = List("`return` expressions are not supported inside CPS computations")
    ),
    NegCase(
      name = "early return before shift in unannotated CPS def rejected",
      code = """
        |import cps.*
        |object Neg27:
        |  def bad(b: Boolean) =
        |    if b then return 0
        |    shift[Int, Int](k => k(10))
      """.stripMargin,
      expectedErrorSubstrings = List("`return` expressions are not supported inside CPS computations")
    ),
    NegCase(
      name = "early return inside CPS-annotated def rejected",
      code = """
        |import cps.*
        |object Neg28:
        |  def bad(): Int cps Int =
        |    return shiftUnit[Int, Int](1)
      """.stripMargin,
      expectedErrorSubstrings = List("`return` expressions are not supported inside CPS computations")
    ),
    // -------------------------------------------------------------------------
    // Capture Checking & Separation Checking negative tests
    // -------------------------------------------------------------------------
    NegCase(
      name = "cc: escaping LocalCont via returned pure thunk rejected",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg29:
        |  def bad(): () -> Int =
        |    reset[() -> Int, () -> Int] {
        |      val x = shiftLocal[() -> Int, Int] { k => () => k(42)() }
        |      () => x
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("() ->{k} Int", "() -> Int")
    ),
    NegCase(
      name = "cc: escaping LocalCont into pure coroutine Step.Yield rejected",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg30:
        |  enum Step:
        |    case Done(r: Int)
        |    case Yield(v: Int, next: () -> Step)
        |  def bad(): Step =
        |    reset[Step, Step] {
        |      val x = shiftLocal[Step, Int] { k => Step.Yield(1, () => k(42)) }
        |      Step.Done(x)
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("LocalCont", "Neg30.Step^?", "Required:")
    ),
    NegCase(
      name = "cc: escaping LocalCont into outer mutable var rejected",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg31:
        |  def bad(): Int =
        |    var saved: Int => Int = x => x
        |    reset[Int, Int] {
        |      val x = shiftLocal[Int, Int] { k =>
        |        saved = a => k(a)
        |        0
        |      }
        |      x + 1
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("LocalCont")
    ),
    NegCase(
      name = "cc: returning LocalCont directly inside Option[LocalCont] rejected",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg32:
        |  def bad(): Option[LocalCont[Int, Option[Any]]] =
        |    reset[Option[LocalCont[Int, Option[Any]]], Option[LocalCont[Int, Option[Any]]]] {
        |      val x = shiftLocal[Option[LocalCont[Int, Option[Any]]], Int] { k => Some(k) }
        |      None
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("captures the root capability `cap`", "LocalCont")
    ),
    NegCase(
      name = "cc/sep: double-resuming OneShotCont rejected by separation checking",
      code = """
        |import language.experimental.captureChecking
        |import language.experimental.separationChecking
        |import cps.*
        |object Neg33:
        |  def bad(): Int =
        |    reset[Int, Int] {
        |      val x = shiftOneShot[Int, Int] { k =>
        |        k.resume(1) + k.resume(2)
        |      }
        |      x + 1
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("Separation failure", "@consume")
    ),
    NegCase(
      name = "cc/sep: resuming OneShotCont inside a while loop rejected by separation checking",
      code = """
        |import language.experimental.captureChecking
        |import language.experimental.separationChecking
        |import cps.*
        |object Neg34:
        |  def bad(): Int =
        |    reset[Int, Int] {
        |      val x = shiftOneShot[Int, Int] { k =>
        |        var i = 0
        |        var acc = 0
        |        while i < 2 do
        |          acc += k.resume(i)
        |          i += 1
        |        acc
        |      }
        |      x + 1
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("Separation failure", "appears in a loop")
    ),
    NegCase(
      name = "cc/sep: resuming OneShotCont in condition and then-branch rejected",
      code = """
        |import language.experimental.captureChecking
        |import language.experimental.separationChecking
        |import cps.*
        |object Neg34b:
        |  def bad(): Int =
        |    reset[Int, Int] {
        |      val x = shiftOneShot[Int, Int] { k =>
        |        if k.resume(1) > 0 then k.resume(2) else 0
        |      }
        |      x + 1
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("Separation failure", "no longer available")
    ),
    NegCase(
      name = "cc/sep: escaping OneShotCont via returned closure rejected",
      code = """
        |import language.experimental.captureChecking
        |import language.experimental.separationChecking
        |import cps.*
        |object Neg35:
        |  def bad(): () -> Int =
        |    reset[() -> Int, () -> Int] {
        |      val x = shiftOneShot[() -> Int, Int] { k => () => k.resume(42)() }
        |      () => x
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("() ->{k} Int", "() -> Int")
    ),
    NegCase(
      name = "cc: escaping Jump capability via returned closure rejected",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg36:
        |  def bad(): () -> Int =
        |    withJump[() -> Int] { exit =>
        |      () => exit.abort(() => 42)
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("() ->{exit} Int", "() -> Int")
    ),
    NegCase(
      name = "cc: escaping Jump capability via reified CPS computation rejected",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg37:
        |  def bad(): (Int cps Int)^ =
        |    withJump[(Int cps Int)^] { exit =>
        |      reify {
        |        val x = shiftLocal[Int, Int](k => k(10))
        |        exit.abort(shiftUnit[Int, Int](x))
        |      }
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("cannot")
    ),
    NegCase(
      name = "cc: escaping scoped Arena via reify past withArena rejected",
      code = """
        |import language.experimental.captureChecking
        |import scala.caps.*
        |import scala.caps.unsafe.untrackedCaptures
        |import cps.*
        |object Neg38:
        |  final class Arena extends caps.Sharable:
        |    @untrackedCaptures private var n = 0
        |    def alloc(x: Int): Int = { n += x; n }
        |  def withArena[R](body: Arena => R): R = body(new Arena)
        |  def bad(): (Int cps Int)^ =
        |    withArena { arena =>
        |      reify {
        |        val x = shiftLocal[Int, Int](k => k(arena.alloc(1)))
        |        x + arena.alloc(2)
        |      }
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("cps.CPS[Int, Int]^{arena}", "cannot be included in outer capture set")
    ),
    NegCase(
      name = "cc: shifting inside withArena when reset is outside withArena rejected (prevents use-after-close)",
      code = """
        |import language.experimental.captureChecking
        |import scala.caps.*
        |import scala.caps.unsafe.untrackedCaptures
        |import cps.*
        |object Neg39:
        |  final class Arena extends caps.Sharable:
        |    @untrackedCaptures private var n = 0
        |    def alloc(x: Int): Int = { n += x; n }
        |  def withArena[R](body: Arena => R): R = body(new Arena)
        |  def bad(): Int =
        |    reset[Int, Int] {
        |      withArena { arena =>
        |        val x = shiftLocal[Int, Int](k => k(arena.alloc(1)))
        |        x + arena.alloc(2)
        |      }
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("arena", "cannot be included in outer capture set")
    ),
    NegCase(
      name = "cc: standard shift continuation cannot escape into pure coroutine Step.Yield",
      code = """
        |import language.experimental.captureChecking
        |import cps.*
        |object Neg40:
        |  enum Step:
        |    case Done(r: Int)
        |    case Yield(v: Int, next: () -> Step)
        |  def bad(): Step =
        |    reset[Step, Step] {
        |      val x = shift[Step, Int](k => Step.Yield(1, () => k(42)))
        |      Step.Done(x)
        |    }
      """.stripMargin,
      expectedErrorSubstrings = List("Neg40.Step^?", "Required:")
    )
  )

  private def runCase(
      nc: NegCase,
      pluginJar: String,
      compileCp: String,
      tmpDir: Path
  ): (Boolean, String) =
    val srcFile = tmpDir.resolve(s"NegCase_${nc.hashCode.abs}.scala")
    val outDir = Files.createTempDirectory(tmpDir, "out_")
    Files.writeString(srcFile, nc.code)

    val reporter = new StoreReporter(null)
    val args = Array(
      "-classpath", compileCp,
      s"-Xplugin:$pluginJar",
      "-Ycheck:all",
      "-d", outDir.toString,
      srcFile.toString
    )

    try
      val driver = new Driver
      driver.process(args, reporter)
      val errs = reporter.allErrors
      val allMsgs = errs.map(_.message)
      if errs.isEmpty then
        (false, "Expected compilation error, but compiled successfully!")
      else
        val joined = allMsgs.mkString("\n")
        val missing = nc.expectedErrorSubstrings.filterNot(joined.contains)
        if missing.isEmpty then
          (true, allMsgs.headOption.getOrElse("error reported").linesIterator.next())
        else
          (false, s"Missing expected error substrings $missing in:\n$joined")
    catch
      case ex: Throwable =>
        (false, s"Compiler crashed with ${ex.getClass.getName}: ${ex.getMessage}")

  def main(args: Array[String]): Unit =
    val pluginJar = sys.props.getOrElse(
      "cps.plugin.jar",
      sys.error("Missing -Dcps.plugin.jar system property")
    )
    val compileCp = sys.props.getOrElse(
      "cps.compile.cp",
      sys.error("Missing -Dcps.compile.cp system property")
    )

    val tmpDir = Files.createTempDirectory("cps-neg-tests-")
    var passed = 0
    var failed = 0

    try
      for nc <- cases do
        val (ok, detail) = runCase(nc, pluginJar, compileCp, tmpDir)
        if ok then
          passed += 1
          println(s"[NEG PASS] ${nc.name} => $detail")
        else
          failed += 1
          println(s"[NEG FAIL] ${nc.name} => $detail")
    finally
      // Clean up temporary directory
      def deleteRec(p: Path): Unit =
        if Files.isDirectory(p) then
          val stream = Files.list(p)
          try stream.forEach(deleteRec)
          finally stream.close()
        Files.deleteIfExists(p)
      deleteRec(tmpDir)

    println(s"\nNegative tests summary: $passed passed, $failed failed.")
    if failed > 0 then sys.exit(1)
