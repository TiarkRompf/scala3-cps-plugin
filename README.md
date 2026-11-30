# scala3-cps-plugin

A standalone Scala 3 `ResearchPlugin` implementing **single-pass, type-directed selective CPS conversion** with full support for the **Danvy–Filinski CPS hierarchy** and **polymorphic answer types**.

## Architecture

Instead of backtracking on untyped trees (`CPSException`) or splitting inference from a separate post-typer CPS phase, the plugin replaces Scala 3's `TyperPhase` with `CpsTyperPhase` and installs `CpsTyper` (`extends Typer`):

- **`cpsLib`** ([CPS.scala](cpsLib/src/main/scala/cps/CPS.scala)):
  - **Zero-allocation `opaque type CPS[M, +A] = Any`** (*Deprecating the Observer Pattern*, Appendix A): pure `shiftUnit(x)` values are stored unboxed directly as `x` with zero wrapper allocation (`Escaped` tags nested first-class `Suspended`/`Escaped` values to preserve exact bijection for all `A`), and `flatMap`/`map`/`lift` stay on the zero-allocation trivial fast path whenever no `shift` suspends dynamically.
  - Left-nested tower answer types: Level 1 `CPS[R1, A]`, Level 2 `CPS[CPS[R2, R1], A]`, Level 3 `CPS[CPS[CPS[R3, R2], R1], A]`
  - Primitives: `shiftUnit`, `shift`, `lift`, `reify`, `@uncps`, and multi-level `reset` via `Resettable[M, R]`
  - Control-flow combinators: `whileLoopPureCond` / `whileLoopPureBody` / `whileLoop` (O(1) stack native JVM `while` loop whenever iterations stay `isTrivial`, suspending via `flatMap` only on dynamic `shift`), plus `tryCatch` and `tryFinally` (protecting outer continuations from being intercepted by inner `catch`/`finally` handlers, nesting arbitrarily deep)
- **`cpsPlugin`** ([CpsPlugin.scala](cpsPlugin/src/main/scala/cps/plugin/CpsPlugin.scala), [CpsTyperPhase.scala](cpsPlugin/src/main/scala/cps/plugin/CpsTyperPhase.scala), [CpsTyper.scala](cpsPlugin/src/main/scala/cps/plugin/CpsTyper.scala)):
  - **Single-pass `CpsFrame`**: each method, lambda (`$anonfun`), `lazy val`, `if` branch, `match` case, `while` condition/body, `try`/`catch`/`finally` clause, and `CPS`-typed argument (e.g., `reset { ... }`, `reify(...)`, `=> CPS[M, A]`) opens an isolated `CpsFrame`.
  - **Non-tail unwrapping & soundness guards**: in `typedUnadapted` and `adapt`, any non-tail `CPS[M, A]` expression (unless `@uncps`, expected `CPS`, or a CPS extension method such as `.run`/`.flatMap`/`.map`/`.isTrivial`/`.getTrivial`) allocates a fresh placeholder symbol `cps$k: A`, records `FrameEntry.Bind`, and immediately returns `ref(cps$k)`. Tail `CPS[M, A]` values are never silently discarded to `Unit`; shifts cannot escape pure by-name arguments (`=> T`), pattern-match guards, or coexist with early `return`.
  - **Exact left-to-right CBV order**: `typedBlock` interleaves statements with `Bind`s in source order; `typedApply` lifts earlier non-trivial receivers, curried parameter lists, positional/varargs arguments (`List`, `Vector`, `s"..."`), and reconstructs exact source order across reordered named arguments; `typedAssign` lifts effectful field-assignment receivers; right-associative infix operators preserve left-to-right CBV order; short-circuit `&&` and `||` desugar to `if`.
  - **Control flow (`while` and `try`/`catch`/`finally`)**: `typedWhileDo` lowers CPS loops to `CPS.whileLoopPureCond`/`whileLoopPureBody`/`whileLoop` (staying a plain JVM `while` when pure); `typedCpsTry`/`typedCpsParsedTry` lower CPS `try`/`catch`/`finally` to `CPS.tryCatch`/`CPS.tryFinally` (staying a plain `tpd.Try` when pure).
  - **Speculative typing & overload resolution**: every `FrameEntry` records its `TyperState`; entries produced during non-committable `explore` are tracked per `(TyperState, specArg)` and promoted in exact source order if `FunProto.cacheTypedArg` reuses the typed tree for the winning overload.
  - **CPS hierarchy lifting**: on frame exit, `suffixJoin` computes the deepest compatible answer type across all `Bind`s, tail, and expected `CPS`, recursively inserting `CPS.lift` for strict suffixes and folding right-to-left into `flatMapCps` / `shiftUnit` with `changeNonLocalOwners` hygiene.
  - **Polymorphic & unannotated inference**: `simplify` locks uninstantiated CPS answer-type `TypeVar`s for the lifetime of the enclosing `CpsFrame`; `answerTypeHint` propagates concrete and partially-defined answer types (e.g. `Int => ?R`, `reset`'s `?M` bounds, `inheritedMHint`) into `shift(...)` and polymorphic ops like `ask`/`get`; `adapt` preserves expected `CPS[M, A]` across polymorphic 0-arg references and implicit `(using ...)` calls (including nested unannotated `reset { reset { ... } }`); `typedFunctionValue` permits unannotated `k: ?A => ?M` inside `shift(k => ...)`.
- **`cpsSeparateLib`** ([SeparateLib.scala](cpsSeparateLib/src/main/scala/cpsseplib/SeparateLib.scala)):
  - Precompiled library built in a separate compilation unit with `-Xplugin` and `-Ycheck:all`, verifying TASTy round-tripping of opaque `CPS`, unannotated inferred return types, `@uncps`, `CPS2`/`CPS3`, `=> CPS[M, A]`, `while`, and `try`/`catch`.
- **`cpsTests`** ([CpsTests.scala](cpsTests/src/main/scala/CpsTests.scala), [InferenceTests.scala](cpsTests/src/main/scala/InferenceTests.scala), [Icfp2009Tests.scala](cpsTests/src/main/scala/Icfp2009Tests.scala), [BackpropTests.scala](cpsTests/src/main/scala/BackpropTests.scala), [ControlFlowTests.scala](cpsTests/src/main/scala/ControlFlowTests.scala), [SymExecTests.scala](cpsTests/src/main/scala/SymExecTests.scala), [EdgeCaseTests.scala](cpsTests/src/main/scala/EdgeCaseTests.scala), [EffectsTests.scala](cpsTests/src/main/scala/EffectsTests.scala), [PplTests.scala](cpsTests/src/main/scala/PplTests.scala)):
  - Compiled with `-Xplugin:<cpsPlugin.jar>` and `-Ycheck:all`.
  - **233 positive assertions** covering unannotated defs/lambdas, minimal/zero-annotation inference, zero-allocation `opaque type CPS` & `Escaped` nesting, CBV order (blocks, curried calls, varargs, string interpolation, reordered named args, field assignments, right-associative `::`), ICFP 2009 examples, Reverse-Mode AD (1st & Level-2 2nd derivatives), `while` loops (up to 1,000,000 iterations on the Appendix A fast path & Level-2 `while`), `try`/`catch`/`finally` (including nested & multi-shot), Guannan Wei-style CPS symbolic execution & abstract interpretation, overloaded/polymorphic call-site inference, separate compilation across TASTy, **Algebraic Effects & Handlers** (deep, shallow, Level-2 global vs. backtracking state, Level-3 3-effect tower), and **Probabilistic Programming** (exact discrete Bayes/Monty Hall, Importance Sampling, and multi-shot Sequential Monte Carlo particle filtering verified against an exact Kalman filter).
- **`cpsNegTests`** ([NegativeTests.scala](cpsNegTests/src/main/scala/NegativeTests.scala)):
  - Invokes the Scala 3 compiler (`dotty.tools.dotc.Driver`) with `-Xplugin:<cpsPlugin.jar>` and `-Ycheck:all` on **28 ill-typed CPS programs**, verifying every case fails cleanly with the expected diagnostic.

## Building and Running

Requires a Scala 3 nightly (for `ResearchPlugin`) and JDK 17+.

```bash
sbt "cpsTests/run" "cpsNegTests/run"
```
