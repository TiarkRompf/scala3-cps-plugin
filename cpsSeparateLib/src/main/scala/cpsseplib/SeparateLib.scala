package cpsseplib

import cps.*

/** Precompiled CPS library compiled in a separate subproject (`cpsSeparateLib`)
 *  to verify TASTy pickling/unpickling of:
 *   - opaque type `CPS[M, +A]`
 *   - unannotated inferred `CPS` return types
 *   - polymorphic answer types and `CPS2` / `CPS3` tower aliases
 *   - `@uncps` reified return types
 *   - by-name CPS parameters `=> CPS[M, A]`
 *   - `while` loops and `try`/`catch` across compilation boundaries
 */
object SeparateLib:

  /** Unannotated CPS method whose inferred `CPS[Int, Int]` return type is pickled into TASTy. */
  def unannotatedAdd(x: Int) =
    val y = shift[Int, Int](k => k(x + 10))
    y * 2

  /** Answer-type polymorphic CPS helper. */
  def polySelect[M, A](b: Boolean, x: A, y: A): A cps M =
    shift[M, A](k => if b then k(x) else k(y))

  /** Reified first-class CPS value with `@uncps` annotation pickled into TASTy. */
  def reifiedInc(x: Int): (Int cps Int) @uncps =
    reify {
      val v = shift[Int, Int](k => k(x + 1) + 100)
      v * 2
    }

  /** Level-2 helper returning `CPS2[Int, Int, Int]` (verifies `CPS2` alias in TASTy). */
  def level2Step(x: Int): CPS2[Int, Int, Int] =
    val a = shift[Int cps Int, Int](k => k(x + 1))
    val b = shift[Int, Int](k2 => k2(a * 10) + 1000)
    b + 5

  /** Level-3 helper returning `CPS3[Int, Int, Int, Int]` (verifies `CPS3` alias in TASTy). */
  def level3Step(x: Int): CPS3[Int, Int, Int, Int] =
    val a = shift[Int cps (Int cps Int), Int](k1 => k1(x + 1))
    val b = shift[Int cps Int, Int](k2 => k2(a + 2))
    val c = shift[Int, Int](k3 => k3(b + 3) + 100)
    c

  /** By-name CPS parameter combinator across TASTy boundary. */
  def lazyUnless[M, A](cond: Boolean, fallback: => A cps M, default: A): A cps M =
    if cond then default else fallback

  /** CPS `while` generator compiled in `cpsSeparateLib`. */
  def emitUpTo(n: Int): Unit cps List[Int] =
    var i = 1
    while i <= n do
      val cur = i
      shift[List[Int], Unit](k => cur :: k(()))
      i += 1

  /** CPS `try`/`catch` compiled in `cpsSeparateLib`. */
  def safeDivCps(a: Int, b: Int): Int cps Int =
    try
      val denom = shift[Int, Int](k => k(b))
      a / denom
    catch
      case _: ArithmeticException => -1

  /** Infix `A cps M` sugar across TASTy boundary (Level 1 & Level 2). */
  def infixAdd(x: Int): Int cps Int =
    val y = shift(k => k(x + 1))
    y * 10

  def infixLevel2(x: Int): Int cps (Int cps Int) =
    val a = shift[Int cps Int, Int](k => k(x + 2))
    val b = shift[Int, Int](k2 => k2(a * 3) + 100)
    b
