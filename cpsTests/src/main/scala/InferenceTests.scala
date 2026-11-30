package cpstests

import cps.*

/** Probing how far we can drop type annotations on `shift`, `reset`, `select`,
 *  `composeCps`, and recursive CPS functions.
 */
object InferenceTests:

  // 1. Tail `shift` under annotated def — zero type args on `shift`
  def select[M](b: Boolean, x: Int, y: Int): CPS[M, Int] =
    shift(k => if b then k(x) else k(y))

  def yieldVal(x: Int): CPS[List[Int], Unit] =
    shift(k => x :: k(()))

  def emitRange(n: Int): CPS[List[Int], Unit] =
    if n <= 0 then ()
    else
      yieldVal(n)
      emitRange(n - 1)

  // 2. Non-tail `shift` inside annotated def — `M` propagated from def, `A` inferred from `k(h)`
  def sumCps(xs: List[Int]): CPS[Int, Int] = xs match
    case Nil    => 0
    case h :: t => shift(k => k(h)) + sumCps(t)

  def prodCps(xs: List[Int]): CPS[Int, Int] = xs match
    case Nil    => 1
    case 0 :: _ => shift(_ => 0)
    case h :: t => h * prodCps(t)

  def nondet(): CPS[Int, Int] =
    val a = shift(k => k(1) + k(10))
    val b = shift(k => k(2) + k(20))
    a + b

  // Expected return type on enclosing `def` propagates `M = Int` through `reset` into `shift`!
  def runNondet(): Int = reset {
    val a = shift(k => k(1) + k(10))
    val b = shift(k => k(2) + k(20))
    a + b
  }

  def runCondShift(): Int = reset {
    if shift(k => k(true) + k(false)) then 10 else 20
  }

  def runScrutShift(): Int = reset {
    shift(k => k(Some(10)) + k(None)) match
      case Some(v) => v + 1
      case None    => 100
  }

  def twice(f: Int => CPS[Int, Int], x: Int) = f(f(x))

  def over(x: Int): Int = x + 1
  def over(x: String): Int = x.length

  def add1(x: Int): Int = x + 1

  def runAll(check: [A] => (String, A, A) => Unit): Unit =
    // Zero type annotations anywhere:
    check("infer: reset(1 + shift(k => k(k(10))))",
      reset { 1 + shift(k => k(k(10))) }, 12)

    check("infer: reset { val a = shift(k => k(10)); a + 1 }",
      reset { val a = shift(k => k(10)); a + 1 }, 11)

    check("infer: reset { add1(shift(_ => 42)) }",
      reset { add1(shift(_ => 42)) }, 42)

    check("infer: reset { val x: Int = shift(_ => 42); 1 + x + 100 }",
      reset { val x: Int = shift(_ => 42); 1 + x + 100 }, 42)

    check("infer: reset { val s = shift(k => k(42)).toString; \"val=\" + s }",
      reset { val s = shift(k => k(42)).toString; "val=" + s }, "val=42")

    check("infer: reset { 1 + select(true, 10, 20) }",
      reset { 1 + select(true, 10, 20) }, 11)

    check("infer: reset { emitRange(4); Nil } (no : List[Int])",
      reset { emitRange(4); Nil }, List(4, 3, 2, 1))

    check("infer: sumCps without shift type args",
      reset { sumCps(List(1, 2, 3, 4)) }, 10)

    check("infer: prodCps without shift type args",
      reset { prodCps(List(2, 3, 0, 5)) }, 0)

    check("infer: nondet() without shift type args",
      reset { nondet() }, 66)

    check("infer: def runNondet(): Int = reset { shift(...) } (zero args on reset & shift)",
      runNondet(), 66)

    check("infer: def runCondShift(): Int = reset { if shift(...) } (zero args on reset & shift)",
      runCondShift(), 30)

    check("infer: def runScrutShift(): Int = reset { shift(...) match ... } (zero args on reset & shift)",
      runScrutShift(), 111)

    check("infer: twice(x => shift(k => k(x + 1)), 10)",
      reset { twice(x => shift(k => k(x + 1)), 10) }, 12)

    check("infer: nested shadowing with unannotated shift",
      reset {
        val x = 1
        val y = { val x = shift(k => k(10)); x + 2 }
        x + y
      }, 13)

    check("infer: overloaded method with unannotated shift",
      reset { over(shift(k => k(10))) + over(shift(k => k("hello"))) }, 16)

    check("infer: inner unannotated lambda (tail shift)",
      reset {
        val f = (x: Int) => shift(k => k(k(x)))
        1 + f(10) + f(20)
      }, 106)

    check("infer: inner unannotated lambda (non-tail shift)",
      reset {
        val g = (x: Int) => 1 + shift(k => k(k(x)))
        g(10)
      }, 12)

    // Answer-type annotation ONLY on `reset[M, R]` — zero annotations on `shift`:
    check("infer: reset[Int, Int] with shift(k => k(1) + k(10))",
      reset[Int, Int] {
        val a = shift(k => k(1) + k(10))
        val b = shift(k => k(2) + k(20))
        a + b
      }, 66)

    check("infer: reset[Int, Int] with shift in if cond",
      reset[Int, Int] {
        if shift(k => k(true) + k(false)) then 10 else 20
      }, 30)

    check("infer: reset[Int, Int] with shift in match scrutinee",
      reset[Int, Int] {
        shift(k => k(Some(10)) + k(None)) match
          case Some(v) => v + 1
          case None    => 100
      }, 111)

    // Level 2: level annotation ONLY on inner `reset[CPS[Int, Int], Int]`, zero on `shift_1`:
    check("infer: Level-2 direct-style shift_1 body without shift type args",
      reset {
        val x = reset[CPS[Int, Int], Int] {
          val a = shift(k1 => k1(10) + k1(20))
          a + 1
        }
        x * 2
      }, 64)

    check("infer: Level-2 distinct answer types with unannotated shift_2",
      reset {
        val x = reset[CPS[String, Int], Int] {
          val a = shift(k => k(10))
          val b = shift(k2 => "[" + k2(20) + "]")
          a + b
        }
        s"res=$x"
      }, "[res=30]")

    check("infer: Level-2 polymorphic select without type args on select",
      reset {
        val r = reset[CPS[String, Int], Int] {
          val a = select(false, 10, 20)
          val b = shift(k2 => "{" + k2(a) + "}")
          b + 5
        }
        s"v=$r"
      }, "{v=25}")
