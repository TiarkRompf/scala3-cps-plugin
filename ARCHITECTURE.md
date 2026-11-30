# Architecture

Instead of backtracking on untyped trees (`CPSException`) or splitting type inference from a separate post-typer CPS phase, `scala3-cps-plugin` is a Scala 3 `ResearchPlugin` that replaces `TyperPhase` with `CpsTyperPhase` and installs `CpsTyper` (`extends Typer`) for **single-pass, type-directed selective CPS conversion** across the full **Danvy–Filinski CPS hierarchy**.

## `cpsLib` — Runtime & Type Representation

Sources: [CPS.scala](cpsLib/src/main/scala/cps/CPS.scala), [ScopedCps.scala](cpsLib/src/main/scala/cps/ScopedCps.scala)

- **Zero-allocation `opaque type CPS[M, +A] = Any`** (*Deprecating the Observer Pattern*, Appendix A):
  - Pure values produced by `shiftUnit(x)` are stored unboxed directly as `x` with zero wrapper allocation whenever `x` is not itself an internal `Suspended`/`Escaped` sentinel.
  - Nested first-class/reified `CPS` values whose runtime representation happens to be `Suspended` or `Escaped` are wrapped in `Escaped(x)`, preserving an exact bijection `Trivial(a) | Suspended(fun)` for every type `A`.
  - `flatMap`, `map`, `lift`, `whileLoop*`, `tryCatch`, and `tryFinally` remain on the zero-allocation trivial fast path whenever no `shift` suspends dynamically.
- **Infix type sugar & CPS hierarchy**:
  - `infix type cps[+A, M] = CPS[M, A]` puts the value type first and has operator precedence strictly between `=>` and `|`/`&`, so `A => B cps M` parses as `A => (B cps M)` and `Int | String cps String` parses as `(Int | String) cps String`.
  - Higher levels of the Danvy–Filinski hierarchy are represented directly by nested answer types:
    - Level 1: `A cps R1` (`CPS[R1, A]`)
    - Level 2: `A cps (R1 cps R2)` (`CPS2[R2, R1, A]`)
    - Level 3: `A cps (R1 cps (R2 cps R3))` (`CPS3[R3, R2, R1, A]`)
  - First-class (reified) computations carry `@uncps`: `(A cps M) @uncps`.
- **Capture-aware CPS signatures (`language.experimental.captureChecking`)**:
  - `shift`, `flatMapCps`, `mapCps`, `lift`, `reify`, `reset`, `whileLoop*`, `tryCatch`, and `tryFinally` propagate capture sets (`(A cps M)^{c}`) transparently for capture-checked clients while remaining 100% compatible with non-CC code.
- **Scoped continuations & direct-jump primitives** ([ScopedCps.scala](cpsLib/src/main/scala/cps/ScopedCps.scala)):
  - `Jump[R]` / `withJump` (`caps.Control` + `scala.util.boundary`): 0-shot, non-escaping abortive continuations compiled directly to jumps (zero CPS closures).
  - `LocalCont[A, M]` / `shiftLocal` (`caps.Control`): multi-shot, non-escaping continuations backed by a LIFO reusable stack pool (`LocalContStack`).
  - `OneShotCont[A, M]` / `shiftOneShot` (`caps.Capability` + `@consume def resume` under `separationChecking`): affine (at-most-1-shot) and non-escaping continuations reclaimed *before* invoking `k(a)`, using O(1) stack slots even across chained shifts inside a single `reset`.
- **Primitives & combinators**:
  - Core primitives: `shiftUnit`, `shift`, `lift`, `reify`, `@uncps`, and multi-level `reset` resolved via `Resettable[M, R]`.
  - Control-flow combinators:
    - `whileLoopPureCond`, `whileLoopPureBody`, `whileLoop`: execute as native O(1)-stack JVM `while` loops whenever iterations stay `isTrivial`, suspending via `flatMapCps` only when a `shift` actually suspends dynamically.
    - `tryCatch`, `tryFinally`: catch/finalize exceptions thrown inside the `try` body (before or after a `shift`) while using an internal `OuterContThrowable` sentinel so exceptions thrown by the outer continuation bypass inner handlers (nesting arbitrarily deep).

## `cpsPlugin` — Single-Pass CPS Typer

Sources: [CpsPlugin.scala](cpsPlugin/src/main/scala/cps/plugin/CpsPlugin.scala), [CpsTyperPhase.scala](cpsPlugin/src/main/scala/cps/plugin/CpsTyperPhase.scala), [CpsTyper.scala](cpsPlugin/src/main/scala/cps/plugin/CpsTyper.scala)

- **Single-pass `CpsFrame` scoping**:
  - Each method, lambda (`$anonfun`), `lazy val`, `if` branch, `match` case, `while` condition/body, `try`/`catch`/`finally` clause, and `CPS`-typed argument (e.g., `reset { ... }`, `reify(...)`, `=> A cps M`) opens an isolated `CpsFrame`.
- **Non-tail unwrapping & soundness guards**:
  - In `typedUnadapted` and `adapt`, any non-tail `CPS[M, A]` expression (unless annotated `@uncps`, expected `CPS`, or a CPS extension method such as `.run`/`.flatMap`/`.map`/`.isTrivial`/`.getTrivial`) allocates a fresh placeholder symbol `cps$k: A`, records `FrameEntry.Bind`, and immediately returns `ref(cps$k)`.
  - Tail `CPS[M, A]` values are never silently discarded to `Unit`; shifts cannot escape pure by-name parameters (`=> T`), pattern-match guards, or coexist with early `return`.
- **Exact left-to-right call-by-value order**:
  - `typedBlock` interleaves pure statements with `Bind`s in source order.
  - `typedApply` lifts earlier non-trivial receivers, curried parameter lists, positional/varargs arguments (`List`, `Vector`, `s"..."`), and reconstructs exact source order across reordered named arguments.
  - `typedAssign` lifts effectful field-assignment receivers; right-associative infix operators (such as `::`) preserve left-to-right CBV order; short-circuit `&&` and `||` desugar to `if`.
- **Control flow (`while`, `try`/`catch`/`finally`, `if`, `match`)**:
  - `typedWhileDo` lowers CPS loops to `CPS.whileLoopPureCond`/`whileLoopPureBody`/`whileLoop` (staying a plain JVM `while` when pure).
  - `typedCpsTry`/`typedCpsParsedTry` lower CPS `try`/`catch`/`finally` to `CPS.tryCatch`/`CPS.tryFinally` (staying a plain `tpd.Try` when pure).
  - `typedIf` and `typedMatchFinish` combine branch value types covariantly inside `CPS[M, A1 | A2]`.
- **Speculative typing & overload resolution**:
  - Every `FrameEntry` records its `TyperState`; entries produced during non-committable `explore` are tracked per `(TyperState, specArg)` and promoted in exact source order if `FunProto.cacheTypedArg` reuses the typed tree for the winning overload.
- **CPS hierarchy lifting**:
  - On frame exit, `suffixJoin` computes the deepest compatible answer type across all `Bind`s, the tail expression, and any expected `CPS` type, recursively inserting `CPS.lift` for strict suffixes and folding right-to-left into `flatMapCps`/`shiftUnit` with `changeNonLocalOwners` hygiene.
- **Polymorphic & unannotated inference**:
  - `simplify` locks uninstantiated CPS answer-type `TypeVar`s for the lifetime of the enclosing `CpsFrame`.
  - `answerTypeHint` propagates concrete and partially-defined answer types (e.g., `Int => ?R`, `reset`'s `?M` bounds, `inheritedMHint`) into `shift(...)` and polymorphic operations like `ask`/`get`.
  - `adapt` preserves expected `CPS[M, A]` across polymorphic 0-arg references and implicit `(using ...)` calls (including nested unannotated `reset { reset { ... } }`); `typedFunctionValue` permits unannotated `k: ?A => ?M` inside `shift(k => ...)`.

## Verification & Separate Compilation

- **`cpsSeparateLib`** ([SeparateLib.scala](cpsSeparateLib/src/main/scala/cpsseplib/SeparateLib.scala)):
  - Precompiled in a separate compilation unit with `-Xplugin` and `-Ycheck:all`, verifying TASTy round-tripping of opaque `CPS`, infix `A cps M`, unannotated inferred return types, `@uncps`, `CPS2`/`CPS3`, `=> A cps M`, `while`, and `try`/`catch`.
- **`cpsTests`** (`278` positive assertions, compiled with `-Xplugin` and `-Ycheck:all`):
  - Covers infix `A cps M` & union branches, unannotated defs/lambdas, minimal/zero-annotation inference, zero-allocation `opaque type CPS` & `Escaped` nesting, CBV order, ICFP 2009 examples, Reverse-Mode AD (1st & Level-2 2nd derivatives), `while` loops (up to 1,000,000 iterations on the Appendix A fast path & Level-2 `while`), `try`/`catch`/`finally`, symbolic execution & abstract interpretation, overloaded/polymorphic call-site inference, separate compilation, algebraic effects & handlers (Level 1–3), probabilistic programming (exact enumeration, importance sampling, SMC particle filtering), and **Capture Checking & Separation Checking** ([CaptureCheckingTests.scala](cpsTests/src/main/scala/CaptureCheckingTests.scala)).
- **`cpsNegTests`** ([NegativeTests.scala](cpsNegTests/src/main/scala/NegativeTests.scala), `41` negative tests):
  - Invokes `dotty.tools.dotc.Driver` with `-Xplugin` and `-Ycheck:all` on ill-typed CPS & capture/separation-checked programs, asserting each fails cleanly with the expected diagnostic (including escaping `LocalCont`/`OneShotCont`/`Jump`/`Arena`, `shift` inside `withArena` with `reset` outside, and double/loop invocation of `@consume` `OneShotCont`).
