package cps

import language.experimental.captureChecking
import language.experimental.separationChecking
import scala.caps.*
import scala.caps.unsafe.untrackedCaptures
import scala.util.boundary

/** Capture-checked scoped continuations and direct-jump control primitives.
 *
 *  Demonstrates four tiers of continuation discipline enforced statically by
 *  Scala 3's Capture Checking (`captureChecking`) and Separation Checking
 *  (`separationChecking`):
 *
 *  1. [[Jump]] / [[withJump]] — **0-shot, non-escaping abortive continuation**:
 *     never captures a resumable continuation at all; compiles directly to a
 *     non-local jump (`scala.util.boundary.break`) with zero CPS closure
 *     allocation. `caps.Control` statically prevents `Jump` from escaping.
 *
 *  2. [[OneShotCont]] / [[shiftOneShot]] — **at-most-1-shot, non-escaping**:
 *     extends exclusive `caps.Capability` with `@consume def resume`. Capture
 *     checking guarantees strict LIFO stack lifetime (cannot escape), and
 *     separation checking guarantees at-most-once invocation (cannot resume
 *     twice, so no stack copying/cloning is ever needed).
 *
 *  3. [[LocalCont]] / [[shiftLocal]] — **multi-shot, non-escaping**:
 *     extends `caps.Control` (`Sharable`). May be invoked 0, 1, or many times
 *     locally (e.g. nondeterminism, backtracking), but capture checking
 *     statically prevents `LocalCont` from escaping `shiftLocal`'s dynamic
 *     extent — making LIFO stack-slot allocation and immediate reclamation
 *     provably free of use-after-free.
 *
 *  4. Standard [[CPS.shift]] — **first-class / capture-tracked**:
 *     propagates captures through `(A cps M)^{c}` so scoped capabilities
 *     (like `Jump` or a scoped `Arena`) cannot escape via `reify` or `shift`.
 */
object ScopedCps:

  // ---------------------------------------------------------------------------
  // 1. Direct-jump abortive continuations (`Jump` + `withJump`)
  // ---------------------------------------------------------------------------

  /** Non-escaping abortive continuation compiled directly to a jump
   *  (`scala.util.boundary.break`), with zero CPS closure allocation.
   */
  final class Jump[-R] private[cps] (
      @untrackedCaptures private val lbl: boundary.Label[R]
  ) extends caps.Control:
    def abort(v: R): Nothing = boundary.break(v)(using lbl)

  /** Delimit a jump target. Capture checking guarantees `Jump[R]` cannot
   *  escape `body` (even via returned closures, outer `var`s, or `reify`).
   */
  def withJump[R](body: Jump[R] => R): R =
    boundary[R] { lbl ?=> body(new Jump(lbl)) }

  // ---------------------------------------------------------------------------
  // 2. Stack-allocated non-escaping multi-shot continuations (`LocalCont`)
  // ---------------------------------------------------------------------------

  /** Diagnostics snapshot for verifying LIFO stack-slot reuse at runtime. */
  final case class StackStats(
      allocatedSlots: Int,
      reuses: Int,
      currentDepth: Int,
      maxDepth: Int
  )

  /** Non-escaping continuation capability backed by a LIFO stack slot.
   *
   *  Because `LocalCont` extends `caps.Control`, Scala 3's capture checker
   *  statically rejects any escape of `k` past `shiftLocal`'s body. Its slot
   *  is therefore safely reclaimed and reused immediately on return from `f`;
   *  the `alive` check guards against use-after-free and is statically
   *  unreachable in capture-checked code.
   */
  final class LocalCont[-A, +M] private[cps] () extends caps.Control:
    @untrackedCaptures private var rawK: AnyRef = null
    @untrackedCaptures private var alive: Boolean = false

    def apply(a: A): M =
      if !alive then
        throw new IllegalStateException("Use-after-free of stack-allocated LocalCont!")
      rawK.asInstanceOf[Any => Any](a).asInstanceOf[M]

    private[cps] def activate(k: Any => Any): Unit =
      rawK = k.asInstanceOf[AnyRef]
      alive = true

    private[cps] def release(): Unit =
      rawK = null
      alive = false

  /** LIFO stack pool of reusable [[LocalCont]] frames (one per nesting depth). */
  object LocalContStack:
    private var slots: Array[AnyRef] = new Array(8)
    private var sp: Int = 0
    private var allocated: Int = 0
    private var reuseCount: Int = 0
    private var peakDepth: Int = 0

    def resetStats(): Unit =
      slots = new Array(8)
      sp = 0
      allocated = 0
      reuseCount = 0
      peakDepth = 0

    def stats: StackStats =
      StackStats(allocated, reuseCount, sp, peakDepth)

    private[cps] def push[A, M](k: A => M): LocalCont[A, M] =
      if sp == slots.length then
        val next = new Array[AnyRef](slots.length * 2)
        System.arraycopy(slots, 0, next, 0, slots.length)
        slots = next
      var raw = slots(sp)
      val slot: LocalCont[A, M] =
        if raw == null then
          val fresh = new LocalCont[A, M]()
          slots(sp) = fresh.asInstanceOf[AnyRef]
          allocated += 1
          fresh
        else
          reuseCount += 1
          raw.asInstanceOf[LocalCont[A, M]]
      sp += 1
      if sp > peakDepth then peakDepth = sp
      slot.activate(k.asInstanceOf[Any => Any])
      slot

    private[cps] def pop(slot: LocalCont[?, ?]): Unit =
      slot.release()
      sp -= 1

  /** Delimited shift whose continuation `k` is statically guaranteed by
   *  capture checking not to escape `f`. Allocates `k` on [[LocalContStack]]
   *  and reclaims its slot immediately when `f` returns.
   */
  def shiftLocal[M, A](f: LocalCont[A, M] => M): (A cps M)^{f} =
    CPS.shift[M, A] { rawK =>
      val slot = LocalContStack.push(rawK)
      try f(slot)
      finally LocalContStack.pop(slot)
    }

  // ---------------------------------------------------------------------------
  // 3. Affine (at-most-once) + non-escaping continuations (`OneShotCont`)
  // ---------------------------------------------------------------------------

  /** Affine (at-most-1-shot) non-escaping continuation capability.
   *
   *  Extends exclusive `caps.Capability` with `@consume def resume`:
   *   - Capture checking guarantees `k` cannot escape `shiftOneShot` (stack extent).
   *   - Separation checking guarantees `k.resume` is called at most once
   *     (no multi-shot stack copying ever needed; 0-shot abort is permitted).
   */
  final class OneShotCont[-A, +M] private[cps] () extends caps.Capability:
    @untrackedCaptures private var rawK: AnyRef = null
    @untrackedCaptures private var alive: Boolean = false

    @consume def resume(a: A): M =
      if !alive then
        throw new IllegalStateException("OneShotCont already consumed or freed!")
      val k = rawK.asInstanceOf[Any => Any]
      // Reclaim slot IMMEDIATELY before invoking `k(a)`: `@consume` +
      // separation checking statically guarantees `this` can never be accessed
      // again, so chained `shiftOneShot` calls inside one `reset` use O(1) slots!
      OneShotContStack.release(this)
      k(a).asInstanceOf[M]

    private[cps] def isAlive: Boolean = alive

    private[cps] def activate(k: Any => Any): Unit =
      rawK = k.asInstanceOf[AnyRef]
      alive = true

    private[cps] def deactivate(): Unit =
      rawK = null
      alive = false

  /** LIFO pool of reusable [[OneShotCont]] frames. Because a consumed
   *  `OneShotCont` is reclaimed *before* invoking `k(a)`, arbitrarily many
   *  sequential `shiftOneShot` calls within a single `reset` reuse 1 slot!
   */
  object OneShotContStack:
    private var freeSlots: Array[AnyRef] = new Array(8)
    private var freeTop: Int = 0
    private var activeCount: Int = 0
    private var allocated: Int = 0
    private var reuseCount: Int = 0
    private var peakActive: Int = 0

    def resetStats(): Unit =
      freeSlots = new Array(8)
      freeTop = 0
      activeCount = 0
      allocated = 0
      reuseCount = 0
      peakActive = 0

    def stats: StackStats =
      StackStats(allocated, reuseCount, activeCount, peakActive)

    private[cps] def push[A, M](k: A => M): OneShotCont[A, M]^ =
      val slot: OneShotCont[A, M]^ =
        if freeTop > 0 then
          freeTop -= 1
          val reused = freeSlots(freeTop)
          freeSlots(freeTop) = null
          reuseCount += 1
          reused.asInstanceOf[OneShotCont[A, M]^]
        else
          allocated += 1
          new OneShotCont[A, M]()
      activeCount += 1
      if activeCount > peakActive then peakActive = activeCount
      slot.activate(k.asInstanceOf[Any => Any])
      slot

    private[cps] def release(slot: OneShotCont[?, ?]^): Unit =
      if slot.isAlive then
        slot.deactivate()
        activeCount -= 1
        if freeTop == freeSlots.length then
          val next = new Array[AnyRef](freeSlots.length * 2)
          System.arraycopy(freeSlots, 0, next, 0, freeSlots.length)
          freeSlots = next
        freeSlots(freeTop) = slot.asInstanceOf[AnyRef]
        freeTop += 1

  /** Delimited shift whose continuation `k` is statically guaranteed by
   *  capture + separation checking to be BOTH non-escaping AND at-most-once.
   */
  def shiftOneShot[M, A](f: OneShotCont[A, M]^ => M): (A cps M)^{f} =
    CPS.shift[M, A] { rawK =>
      val slot = OneShotContStack.push(rawK)
      try f(slot)
      finally OneShotContStack.release(slot)
    }

export ScopedCps.{
  Jump,
  withJump,
  StackStats,
  LocalCont,
  LocalContStack,
  shiftLocal,
  OneShotCont,
  OneShotContStack,
  shiftOneShot
}
