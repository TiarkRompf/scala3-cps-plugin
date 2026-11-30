package cps

import language.experimental.captureChecking
import scala.annotation.StaticAnnotation
import scala.caps.unsafe.untrackedCaptures

/** Marks a `CPS[M, A]` expression or expected type so the CPS typer
 *  leaves it first-class (does not unwrap it into the enclosing frame).
 */
final class uncps extends StaticAnnotation

/** Continuation-passing computation with answer type `M` and result type `A`.
 *
 *  Zero-allocation `isTrivial` representation (refined from Maier, Rompf &
 *  Odersky, "Deprecating the Observer Pattern", Appendix A):
 *   - Pure values produced by `shiftUnit(x)` are stored **unboxed** directly
 *     as `x` with zero wrapper allocation whenever `x` is not itself an
 *     internal `Suspended`/`Escaped` sentinel.
 *   - Nested first-class/reified `CPS` values whose runtime representation
 *     happens to be `Suspended` or `Escaped` are wrapped in `Escaped(x)`,
 *     preserving exact bijection `Trivial(a) | Suspended(fun)` for all `A`.
 *   - `flatMap`, `map`, `lift`, `whileLoop*`, and `tryCatch`/`tryFinally`
 *     stay completely on the trivial fast path (zero closure allocation and
 *     native O(1)-stack JVM `while` loops) whenever no `shift` suspends
 *     dynamically.
 *
 *  Higher levels of the Danvy-Filinski CPS hierarchy are represented directly
 *  by left-nested answer types:
 *   - Level 1: `CPS[R1, A]`
 *   - Level 2: `CPS[CPS[R2, R1], A]`
 *   - Level 3: `CPS[CPS[CPS[R3, R2], R1], A]`
 */
opaque type CPS[M, +A] = Any

object CPS:
  private final class Suspended[M, +A](@untrackedCaptures val fun: (A => M) => M)

  /** Tag box used only when a trivial value `x: A` is itself a `Suspended`
   *  or `Escaped` instance (e.g. a reified `CPS[N, B]` returned via `shiftUnit`),
   *  guaranteeing `shiftUnit(x).isTrivial == true` for every possible `A`.
   */
  private final class Escaped(val value: Any)

  /** Sentinel wrapper used by `tryCatch` / `tryFinally` so exceptions thrown by
   *  the outer continuation `k` (after the `try` block exits) bypass the `try`'s
   *  catch/finally handlers and rethrow cleanly (nesting arbitrarily deep).
   */
  private final class OuterContThrowable(val cause: Throwable)
      extends Throwable(null, cause, false, false)

  extension [M, A](self: CPS[M, A]^)
    def isTrivial: Boolean =
      !self.isInstanceOf[Suspended[?, ?]]

    def getTrivial: A =
      if self.isInstanceOf[Escaped] then
        self.asInstanceOf[Escaped].value.asInstanceOf[A]
      else
        self.asInstanceOf[A]

    def run(k: A => M): M = self match
      case s: Suspended[M, A] @unchecked => s.fun(k)
      case e: Escaped                    => k(e.value.asInstanceOf[A])
      case raw                           => k(raw.asInstanceOf[A])

    def flatMap[B](f: A => CPS[M, B]^): CPS[M, B]^{self, f} =
      flatMapCps(self, f)

    def map[B](f: A => B): CPS[M, B]^{self, f} =
      mapCps(self, f)

  def flatMapCps[M, A, B](c: CPS[M, A]^, f: A => CPS[M, B]^): CPS[M, B]^{c, f} = c match
    case s: Suspended[M, A] @unchecked =>
      new Suspended[M, B](k => s.fun(a => run(f(a))(k)))
    case e: Escaped =>
      f(e.value.asInstanceOf[A])
    case raw =>
      f(raw.asInstanceOf[A])

  def mapCps[M, A, B](c: CPS[M, A]^, f: A => B): CPS[M, B]^{c, f} = c match
    case s: Suspended[M, A] @unchecked =>
      new Suspended[M, B](k => s.fun(a => k(f(a))))
    case e: Escaped =>
      shiftUnit(f(e.value.asInstanceOf[A]))
    case raw =>
      shiftUnit(f(raw.asInstanceOf[A]))

  def apply[M, A](run: (A => M) => M): CPS[M, A]^{run} =
    new Suspended(run)

  /** Pure value lifted into `CPS[M, A]` (zero-allocation trivial fast path). */
  def shiftUnit[M, A](x: A): CPS[M, A] =
    if x.isInstanceOf[Suspended[?, ?]] || x.isInstanceOf[Escaped] then
      new Escaped(x)
    else
      x

  /** Delimited control capture at answer type `M`. */
  def shift[M, A](f: (A => M) => M): CPS[M, A]^{f} =
    new Suspended(f)

  /** Lift a computation from outer answer type `R2` to one level deeper `CPS[R2, R1]`.
   *  Preserves `isTrivial` with zero allocation on the fast path.
   */
  def lift[R1, R2, A](e: CPS[R2, A]^): CPS[CPS[R2, R1], A]^{e} = e match
    case _: Suspended[?, ?] =>
      new Suspended[CPS[R2, R1], A](k => flatMapCps(e, k))
    case _ =>
      e

  /** Keep a `CPS[M, A]` value first-class without unwrapping. */
  def reify[M, A](x: CPS[M, A]^): (CPS[M, A]^{x}) @uncps = x

  /** Delimit a CPS computation at any level of the hierarchy:
   *   - Level 1: `CPS[R, R] => R`
   *   - Level k+1: `CPS[CPS[M_k, R1], R1] => CPS[M_k, R1]`
   */
  def reset[M, R](body: CPS[M, R]^)(using ev: Resettable[M, R]): M =
    run(body)(ev.idCont)

  /** Stack-safe CPS `while` loop (pure condition, CPS body) using the
   *  Appendix A `isTrivial` fast path from "Deprecating the Observer Pattern":
   *  executes as a native JVM `while` loop with O(1) stack and zero wrapper
   *  allocation whenever `body()` does not dynamically suspend.
   */
  def whileLoopPureCond[M](cond: () => Boolean, body: () => CPS[M, Unit]^): CPS[M, Unit]^{cond, body} =
    while cond() do
      val b = body()
      if !isTrivial(b) then
        return flatMapCps(b, (_: Unit) => whileLoopPureCond(cond, body))
    shiftUnit[M, Unit](())

  /** Stack-safe CPS `while` loop (CPS condition, pure body). */
  def whileLoopPureBody[M](cond: () => CPS[M, Boolean]^, body: () => Unit): CPS[M, Unit]^{cond, body} =
    while true do
      val c = cond()
      if isTrivial(c) then
        if getTrivial(c) then body()
        else return shiftUnit[M, Unit](())
      else
        return flatMapCps(c, (cv: Boolean) => {
          if cv then
            body()
            whileLoopPureBody(cond, body)
          else
            shiftUnit[M, Unit](())
        })
    shiftUnit[M, Unit](())

  /** Stack-safe CPS `while` loop (both condition and body in CPS). */
  def whileLoop[M](cond: () => CPS[M, Boolean]^, body: () => CPS[M, Unit]^): CPS[M, Unit]^{cond, body} =
    while true do
      val c = cond()
      if isTrivial(c) then
        if getTrivial(c) then
          val b = body()
          if !isTrivial(b) then
            return flatMapCps(b, (_: Unit) => whileLoop(cond, body))
        else return shiftUnit[M, Unit](())
      else
        return flatMapCps(c, (cv: Boolean) => {
          if cv then
            val b = body()
            if isTrivial(b) then whileLoop(cond, body)
            else flatMapCps(b, (_: Unit) => whileLoop(cond, body))
          else
            shiftUnit[M, Unit](())
        })
    shiftUnit[M, Unit](())

  /** CPS `try { body } catch { handler }`.
   *  Catches exceptions thrown inside `body` (both before and after a `shift`
   *  within `body`), while never catching exceptions thrown by the outer
   *  continuation `k` after the `try` block exits.
   */
  def tryCatch[M, A](
      body: () => CPS[M, A]^,
      handler: Throwable => CPS[M, A]^
  ): CPS[M, A]^{body, handler} =
    val c: CPS[M, A]^{body} =
      try body()
      catch case e: Throwable => return handler(e)
    if isTrivial(c) then c
    else
      new Suspended[M, A](k => {
        try
          run[M, A](c) { a =>
            try k(a)
            catch case t: Throwable => throw new OuterContThrowable(t)
          }
        catch
          case o: OuterContThrowable => throw o.cause
          case e: Throwable          => run(handler(e))(k)
      })

  /** CPS `try { body } finally { fin }`.
   *  Runs `fin` once when `body` exits normally (before invoking outer `k`)
   *  or throws an exception, without re-running `fin` if outer `k` throws.
   */
  def tryFinally[M, A](
      body: () => CPS[M, A]^,
      fin: () => CPS[M, Unit]^
  ): CPS[M, A]^{body, fin} =
    val c: CPS[M, A]^{body} =
      try body()
      catch case e: Throwable => return flatMapCps(fin(), (_: Unit) => throw e)
    if isTrivial(c) then
      val v = getTrivial(c)
      mapCps(fin(), (_: Unit) => v)
    else
      new Suspended[M, A](k => {
        try
          run[M, A](c) { a =>
            run[M, Unit](fin()) { _ =>
              try k(a)
              catch case t: Throwable => throw new OuterContThrowable(t)
            }
          }
        catch
          case o: OuterContThrowable => throw o.cause
          case e: Throwable          => run(fin())(_ => throw e)
      })

infix type cps[+A, M] = CPS[M, A]
type CPS2[R2, R1, A] = CPS[CPS[R2, R1], A]
type CPS3[R3, R2, R1, A] = CPS[CPS[CPS[R3, R2], R1], A]

trait LowPriorityResettable:
  given resetTower[R1, M2]: Resettable[CPS[M2, R1], R1] with
    def idCont: R1 -> CPS[M2, R1] = x => CPS.shiftUnit[M2, R1](x)

trait Resettable[M, -R]:
  def idCont: R -> M

object Resettable extends LowPriorityResettable:
  given resetBase[R]: Resettable[R, R] with
    def idCont: R -> R = x => x

export CPS.{shiftUnit, shift, lift, reify, reset}
