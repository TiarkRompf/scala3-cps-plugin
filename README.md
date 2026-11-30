# scala3-cps-plugin

Direct-style **delimited continuations** (`shift`/`reset`) for Scala 3, implemented as a single-pass, type-directed selective CPS compiler plugin (`ResearchPlugin`) with **Capture Checking** and **Separation Checking** support for scoped continuations and direct jumps.

Highlights:
- **Infix `A cps M` syntax** (`infix type cps[+A, M] = CPS[M, A]`) with minimal or zero type annotations at call sites
- **Full Danvy–Filinski CPS hierarchy** (`A cps R1`, `A cps (R1 cps R2)`, `A cps (R1 cps (R2 cps R3))`, ...) with automatic lifting
- **Zero-allocation fast path** (`opaque type CPS[M, +A] = Any`) and native O(1)-stack `while` loops when no `shift` suspends dynamically
- **Scala 3 Capture & Separation Checking** (`withJump` direct jumps, `shiftLocal` LIFO stack-allocated continuations, `shiftOneShot` `@consume` affine continuations, and capture-tracked `(A cps M)^{c}` for scoped resources)
- Full support for **`if`**, **`match`** (with covariant union types), **`while`**, **`try`/`catch`/`finally`**, **overloading**, and **separate compilation**

For compiler and runtime internals, see [ARCHITECTURE.md](ARCHITECTURE.md).

---

## Using the Plugin in Your Own Project (sbt)

Requires **JDK 17+**, **sbt**, and **Scala `3.7.3-RC1-bin-20250728-95b37a7-NIGHTLY`** (Scala 3 `ResearchPlugin`s link against internal compiler APIs and require an exact Scala version match).

### 1. Publish locally

Clone this repository (check out `cps-cc` for capture-checking support, or `main` without it) and publish `cps-lib` and `cps-plugin` to your local Ivy cache:

```bash
git clone https://github.com/TiarkRompf/scala3-cps-plugin.git
cd scala3-cps-plugin
git checkout cps-cc
sbt publishLocal
```

### 2. Configure your `build.sbt`

```scala
scalaVersion := "3.7.3-RC1-bin-20250728-95b37a7-NIGHTLY"

libraryDependencies += "cps" %% "cps-lib" % "0.1.0-SNAPSHOT"
addCompilerPlugin("cps" % "cps-plugin" % "0.1.0-SNAPSHOT" cross CrossVersion.full)
```

### 3. Write direct-style CPS code

```scala
import cps.*

@main def hello(): Unit =
  val n = reset {
    1 + shift(k => k(k(10)))
  }
  println(n) // 12
```

## Running the Test Suites

To build the plugin and run all positive (`278` assertions) and negative (`41` compiler-rejection tests) suites under `-Ycheck:all`:

```bash
sbt "cpsTests/run" "cpsNegTests/run"
```

---

## Key Examples

### 1. Basics, `A cps M` Syntax & Type Inference

A computation of type `A cps M` produces a value of type `A` inside an enclosing `reset` with answer type `M`. The infix `cps` operator has precedence strictly between `=>` and `|`/`&`, so `A => B cps M` parses as `A => (B cps M)` and `Int | String cps String` parses as `(Int | String) cps String`:

```scala
import cps.*

// Answer type & continuation parameter types are inferred automatically
val r1 = reset { 1 + shift(k => k(k(10))) } // 12

// Unannotated higher-order CPS function
def twice(f: Int => Int cps Int, x: Int) = f(f(x))
val r2 = reset { twice(x => shift(k => k(x + 1)), 10) } // 12

// Covariant union types across `if` / `match` branches
def chooseTag(b: Boolean): Int | String cps String =
  if b then shift(k => k(42)) else "ok"
```

See [InferenceTests.scala](cpsTests/src/main/scala/InferenceTests.scala) and [EdgeCaseTests.scala](cpsTests/src/main/scala/EdgeCaseTests.scala).

### 2. Backtracking & Coroutines

Multi-shot continuations express nondeterminism directly without `for`/monad boilerplate:

```scala
import cps.*

def choose[A, B](xs: List[A]): A cps List[B] = shift(k => xs.flatMap(k))
def fail[B]: Nothing cps List[B]             = shift(_ => Nil)

def pythagorean(n: Int): List[(Int, Int, Int)] = reset {
  val a = choose((1 to n).toList)
  val b = choose((a to n).toList)
  val c = choose((b to n).toList)
  if a * a + b * b == c * c then List((a, b, c)) else fail
}

pythagorean(15) // List((3,4,5), (5,12,13), (6,8,10), (9,12,15))
```

[Icfp2009Tests.scala](cpsTests/src/main/scala/Icfp2009Tests.scala) also includes lazy tree `Iterator`s (`sameFringe`), cooperative multitasking schedulers, async callback-to-direct-style, and Level-2 staged code motion.

### 3. Reverse-Mode Automatic Differentiation (1st & 2nd Order)

Following *"Shift/Reset the Ultimate Backpropagator"* (Wang et al., ICFP 2019), reverse-mode AD needs no tape — the JVM call stack / continuation **is** the backward pass:

```scala
import cps.*

final class NumR(val x: Double, var d: Double = 0.0):
  def +(that: NumR): NumR cps Unit = shift { k =>
    val y = new NumR(this.x + that.x)
    k(y)
    this.d += y.d
    that.d += y.d
  }
  def *(that: NumR): NumR cps Unit = shift { k =>
    val y = new NumR(this.x * that.x)
    k(y)
    this.d += that.x * y.d
    that.d += this.x * y.d
  }

def grad(f: NumR => NumR cps Unit)(x: Double): Double =
  val z = new NumR(x)
  reset { val out = f(z); out.d = 1.0 }
  z.d

// d/dx (x * x + x * x * x) at x = 3.0 => 2*3 + 3*9 = 33.0
grad(x => x * x + x * x * x)(3.0) // 33.0
```

Using Level-2 CPS (`NumRR cps (Unit cps Unit)`), the exact same construction computes **second-order reverse-over-reverse derivatives** (Hessians) without changing user expressions. See [BackpropTests.scala](cpsTests/src/main/scala/BackpropTests.scala).

### 4. Algebraic Effects & Multi-Effect Composition (CPS Hierarchy)

Effects compose across levels of the CPS hierarchy with **no monad transformers** — outer effects are lifted automatically by the plugin. Changing the nesting order of `reset` handlers directly chooses between **global** and **backtracking** state:

```scala
import cps.*

def get[S, R]: S cps (S => (S, R))          = shift(k => s => k(s)(s))
def put[S, R](s: S): Unit cps (S => (S, R)) = shift(k => _ => k(())(s))
def handleState[S, R](init: S)(body: => R cps (S => (S, R))): (S, R) =
  reset[S => (S, R), S => (S, R)] { val r = body; (s: S) => (s, r) }(init)

val (finalState, result) = handleState(10) {
  val s = get
  put(s + 5)
  get * 2
} // (15, 30)
```

See [EffectsTests.scala](cpsTests/src/main/scala/EffectsTests.scala) for deep vs. shallow resumable exceptions, Level-2 `State` + `Amb` in both handler orderings, and a Level-3 `Emit` + `State` + `Amb` tower.

### 5. Direct-Style Probabilistic Programming

Weighted multi-shot continuations support exact discrete Bayesian inference, importance sampling, and Sequential Monte Carlo (SMC) particle filtering over plain `while` loops:

```scala
import cps.*

type Dist[R] = List[(R, Double)]

def categorical[R, A](ws: List[(A, Double)]): A cps Dist[R] =
  shift(k => ws.flatMap((a, p) => if p <= 0.0 then Nil else k(a).map((r, w) => (r, p * w))))

def uniform[R, A](xs: List[A]): A cps Dist[R] =
  categorical(xs.map(x => (x, 1.0 / xs.length)))

def inferExact[R](model: => R cps Dist[R]): Map[R, Double] =
  val grouped = reset[Dist[R], Dist[R]] { List((model, 1.0)) }.groupMapReduce(_._1)(_._2)(_ + _)
  val total = grouped.values.sum
  grouped.view.mapValues(_ / total).toMap

// Monty Hall: switching wins with exact probability 2/3
val winProb = inferExact[Boolean] {
  val doors    = List(0, 1, 2)
  val prize    = uniform(doors)
  val choice   = 0
  val opened   = uniform(doors.filter(d => d != prize && d != choice))
  val switched = doors.find(d => d != choice && d != opened).get
  switched == prize
}(true) // 0.6666666666666666
```

See [PplTests.scala](cpsTests/src/main/scala/PplTests.scala) for Bayes nets, importance sampling, and an SMC particle filter verified against an exact Kalman filter.

### 6. Imperative Control Flow (`while` and `try`/`catch`/`finally`)

`while` loops and `try`/`catch`/`finally` work seamlessly across `shift`. Iterations that do not suspend dynamically execute as a native O(1)-stack JVM `while` loop with zero closure allocation:

```scala
import cps.*

// 1,000,000 iterations with a single dynamic shift halfway through — O(1) stack!
val sum = reset[Int, Int] {
  var i = 0
  var acc = 0
  while i < 1_000_000 do
    if i == 500_000 then acc += shift(k => k(10))
    else acc += 1
    i += 1
  acc
}
```

See [ControlFlowTests.scala](cpsTests/src/main/scala/ControlFlowTests.scala) and [SymExecTests.scala](cpsTests/src/main/scala/SymExecTests.scala) (CPS-driven symbolic execution & abstract interpretation).

### 7. Capture Checking & Separation Checking (Scoped Continuations & Jumps)

With Scala 3's `captureChecking` and `separationChecking`, [ScopedCps.scala](cpsLib/src/main/scala/cps/ScopedCps.scala) enforces continuation lifetimes and shot counts statically:

```scala
import language.experimental.captureChecking
import language.experimental.separationChecking
import cps.*

// 1. Direct-jump abortive continuation (0-shot, non-escaping, zero CPS closures)
def fastProd(xs: List[Int]): Int = withJump[Int] { exit =>
  def loop(rem: List[Int]): Int = rem match
    case Nil    => 1
    case 0 :: _ => exit.abort(0)
    case h :: t => h * loop(t)
  loop(xs)
}

// 2. Multi-shot, non-escaping continuation backed by a LIFO stack pool
def pairs(target: Int): List[(Int, Int)] =
  def chooseLocal[A](xs: List[A]): A cps List[(Int, Int)] =
    shiftLocal[List[(Int, Int)], A](k => xs.flatMap(a => k(a)))
  reset[List[(Int, Int)], List[(Int, Int)]] {
    val x = chooseLocal(List(1, 2, 3, 4))
    val y = chooseLocal(List(3, 4, 5, 6))
    if x + y == target then List((x, y)) else Nil
  }

// 3. Affine (at-most-1-shot) + non-escaping continuation (`@consume def resume`)
//    Statically rejects both escaping `k` AND calling `k.resume` twice or in a loop!
val affineSum = reset[Int, Int] {
  val x = shiftOneShot[Int, Int](k => k.resume(20) + 1)
  x * 2
} // 41
```

Capture sets also propagate through `(A cps M)^{c}` so scoped resources (like an `Arena`) can be used safely across `shift`, `while`, `if`, and local `reify`, while escaping past `withArena` is rejected at compile time. See [CaptureCheckingTests.scala](cpsTests/src/main/scala/CaptureCheckingTests.scala) and [NegativeTests.scala](cpsNegTests/src/main/scala/NegativeTests.scala).

---

## Repository Layout

| Path | Description |
| --- | --- |
| [cpsLib/](cpsLib/src/main/scala/cps/) | Zero-allocation `opaque type CPS[M, +A]`, `A cps M` infix sugar, capture-aware primitives, and [ScopedCps.scala](cpsLib/src/main/scala/cps/ScopedCps.scala) (`withJump`, `shiftLocal`, `shiftOneShot`) |
| [cpsPlugin/](cpsPlugin/src/main/scala/cps/plugin/) | Scala 3 `ResearchPlugin` (`CpsPlugin`, `CpsTyperPhase`, `CpsTyper`) |
| [cpsSeparateLib/](cpsSeparateLib/src/main/scala/cpsseplib/SeparateLib.scala) | Separate compilation & TASTy round-trip test library |
| [cpsTests/](cpsTests/src/main/scala/CpsTests.scala) | Positive test & example suite (`278` assertions) |
| [cpsNegTests/](cpsNegTests/src/main/scala/NegativeTests.scala) | Negative compiler-rejection test suite (`41` tests) |
| [ARCHITECTURE.md](ARCHITECTURE.md) | Detailed compiler & runtime architecture |
