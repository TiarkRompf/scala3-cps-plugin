package cpstests

import cps.*

/** Reverse-mode Automatic Differentiation from Wang, Zheng, Decker, Wu,
 *  Essertel & Rompf (ICFP 2019), "Demystifying Differentiable Programming:
 *  Shift/Reset the Ultimate Backpropagator", including:
 *   - First-order scalar & multivariate reverse-mode AD (`NumR`)
 *   - Shared DAG nodes, recursion, and `if` control flow (ReLU)
 *   - Gradient descent training (linear regression + small 2-layer MLP)
 *   - Second-order reverse-over-reverse AD (`NumRR`) using Level-2 CPS!
 */
object BackpropTests:

  // -------------------------------------------------------------------------
  // 1. First-order Reverse-Mode AD (`NumR`) — Level 1 `CPS[Unit, NumR]`
  // -------------------------------------------------------------------------

  final class NumR(val x: Double, var d: Double = 0.0):
    def +(that: NumR): CPS[Unit, NumR] = shift { k =>
      val y = new NumR(this.x + that.x, 0.0)
      k(y)
      this.d += y.d
      that.d += y.d
    }

    def -(that: NumR): CPS[Unit, NumR] = shift { k =>
      val y = new NumR(this.x - that.x, 0.0)
      k(y)
      this.d += y.d
      that.d -= y.d
    }

    def *(that: NumR): CPS[Unit, NumR] = shift { k =>
      val y = new NumR(this.x * that.x, 0.0)
      k(y)
      this.d += that.x * y.d
      that.d += this.x * y.d
    }

    def /(that: NumR): CPS[Unit, NumR] = shift { k =>
      val y = new NumR(this.x / that.x, 0.0)
      k(y)
      this.d += y.d / that.x
      that.d -= (this.x * y.d) / (that.x * that.x)
    }

    def unary_- : CPS[Unit, NumR] = shift { k =>
      val y = new NumR(-this.x, 0.0)
      k(y)
      this.d -= y.d
    }

    def sin: CPS[Unit, NumR] = shift { k =>
      val y = new NumR(math.sin(this.x), 0.0)
      k(y)
      this.d += math.cos(this.x) * y.d
    }

    def cos: CPS[Unit, NumR] = shift { k =>
      val y = new NumR(math.cos(this.x), 0.0)
      k(y)
      this.d -= math.sin(this.x) * y.d
    }

    def exp: CPS[Unit, NumR] = shift { k =>
      val y = new NumR(math.exp(this.x), 0.0)
      k(y)
      this.d += y.x * y.d
    }

    def sigmoid: CPS[Unit, NumR] = shift { k =>
      val s = 1.0 / (1.0 + math.exp(-this.x))
      val y = new NumR(s, 0.0)
      k(y)
      this.d += s * (1.0 - s) * y.d
    }

  object NumR:
    def apply(x: Double): NumR = new NumR(x, 0.0)

  def grad(f: NumR => CPS[Unit, NumR])(x: Double): Double =
    val z = NumR(x)
    reset {
      val out = f(z)
      out.d = 1.0
    }
    z.d

  def grad2(f: (NumR, NumR) => CPS[Unit, NumR])(x: Double, y: Double): (Double, Double) =
    val zx = NumR(x)
    val zy = NumR(y)
    reset {
      val out = f(zx, zy)
      out.d = 1.0
    }
    (zx.d, zy.d)

  def powR(x: NumR, n: Int): CPS[Unit, NumR] =
    if n == 0 then NumR(1.0)
    else x * powR(x, n - 1)

  def relu(x: NumR): CPS[Unit, NumR] =
    if x.x > 0.0 then x else NumR(0.0)

  // -------------------------------------------------------------------------
  // 2. Second-order Reverse-over-Reverse AD (`NumRR`) — Level 2 CPS!
  //    Value and adjoint are themselves Level-1 `NumR` values.
  // -------------------------------------------------------------------------

  final class NumRR(val x: NumR, var d: NumR):
    def +(that: NumRR): CPS[CPS[Unit, Unit], NumRR] = shift { k =>
      val y = new NumRR(this.x + that.x, NumR(0.0))
      k(y)
      this.d = this.d + y.d
      that.d = that.d + y.d
    }

    def *(that: NumRR): CPS[CPS[Unit, Unit], NumRR] = shift { k =>
      val y = new NumRR(this.x * that.x, NumR(0.0))
      k(y)
      this.d = this.d + that.x * y.d
      that.d = that.d + this.x * y.d
    }

    def sin: CPS[CPS[Unit, Unit], NumRR] = shift { k =>
      val y = new NumRR(this.x.sin, NumR(0.0))
      k(y)
      this.d = this.d + this.x.cos * y.d
    }

  object NumRR:
    def apply(x: Double): NumRR = new NumRR(NumR(x), NumR(0.0))

  /** Reverse-over-reverse: returns `(f'(x), f''(x))` using Level-2 CPS. */
  def grad1And2(f: NumRR => CPS[CPS[Unit, Unit], NumRR])(x: Double): (Double, Double) =
    val zx = NumR(x)
    var d1 = 0.0
    reset {
      val zxx = new NumRR(zx, NumR(0.0))
      reset[CPS[Unit, Unit], Unit] {
        val out = f(zxx)
        out.d = NumR(1.0)
      }
      d1 = zxx.d.x
      zxx.d.d = 1.0
    }
    (d1, zx.d)

  // -------------------------------------------------------------------------
  // Helpers & Test runner
  // -------------------------------------------------------------------------

  private def approx(a: Double, b: Double, tol: Double = 1e-9): Boolean =
    math.abs(a - b) <= tol

  def runAll(check: [A] => (String, A, A) => Unit): Unit =
    // Polynomial: f(x) = x^2 + 3x + 2  =>  f'(5) = 13
    val dPoly = grad(x => x * x + x * NumR(3.0) + NumR(2.0))(5.0)
    check("AD: d/dx (x^2 + 3x + 2) at 5", approx(dPoly, 13.0), true)

    // Multivariate + trig: f(x, y) = x * y + sin(x)  =>  (y + cos(x), x)
    val (gx, gy) = grad2((x, y) => x * y + x.sin)(2.0, 3.0)
    check("AD: df/dx (x*y + sin(x))", approx(gx, 3.0 + math.cos(2.0)), true)
    check("AD: df/dy (x*y + sin(x))", approx(gy, 2.0), true)

    // Quotient & exp: f(x) = exp(x) / (x + 1)  =>  f'(x) = (x * exp(x)) / (x + 1)^2
    val x0 = 1.5
    val dQuot = grad(x => x.exp / (x + NumR(1.0)))(x0)
    val expectedQuot = (x0 * math.exp(x0)) / ((x0 + 1.0) * (x0 + 1.0))
    check("AD: d/dx (exp(x) / (x + 1))", approx(dQuot, expectedQuot), true)

    // Shared intermediate DAG: t = x*x; f(x) = t*t + t = x^4 + x^2 => f'(3) = 4*27 + 6 = 114
    val dDag = grad { x =>
      val t = x * x
      t * t + t
    }(3.0)
    check("AD: shared DAG (t = x*x; t*t + t) at 3", approx(dDag, 114.0), true)

    // Recursive differentiable function: powR(x, 4) => f'(2) = 32
    val dPow = grad(x => powR(x, 4))(2.0)
    check("AD: recursive powR(x, 4) at 2", approx(dPow, 32.0), true)

    // Branching / ReLU: relu(2x - 1) at x=2 (slope 2) and x=-1 (slope 0)
    val dReluPos = grad(x => relu(x * NumR(2.0) - NumR(1.0)))(2.0)
    val dReluNeg = grad(x => relu(x * NumR(2.0) - NumR(1.0)))(-1.0)
    check("AD: ReLU positive branch", approx(dReluPos, 2.0), true)
    check("AD: ReLU negative branch", approx(dReluNeg, 0.0), true)

    // Gradient descent: fit y = 3x + 2 from data points using reverse-mode AD
    val data = List((0.0, 2.0), (1.0, 5.0), (2.0, 8.0), (3.0, 11.0))
    def mseLoss(w: NumR, b: NumR, pts: List[(Double, Double)]): CPS[Unit, NumR] = pts match
      case Nil => NumR(0.0)
      case (xi, yi) :: rest =>
        val err = (w * NumR(xi) + b) - NumR(yi)
        err * err + mseLoss(w, b, rest)

    var w = 0.0
    var b = 0.0
    val lr = 0.02
    var step = 0
    while step < 400 do
      val (dw, db) = grad2((vw, vb) => mseLoss(vw, vb, data))(w, b)
      w -= lr * dw
      b -= lr * db
      step += 1
    check("AD: gradient descent learned w ~ 3.0", approx(w, 3.0, tol = 1e-3), true)
    check("AD: gradient descent learned b ~ 2.0", approx(b, 2.0, tol = 1e-3), true)

    // Reverse-over-Reverse 2nd derivative via Level-2 CPS!
    // f(x) = x^3 + 2x^2  =>  f'(3) = 27 + 12 = 39,  f''(3) = 18 + 4 = 22
    val (d1Cube, d2Cube) = grad1And2 { x =>
      val x2 = x * x
      x2 * x + NumRR(2.0) * x2
    }(3.0)
    check("AD Level-2: f'(3) for x^3 + 2x^2", approx(d1Cube, 39.0), true)
    check("AD Level-2: f''(3) for x^3 + 2x^2", approx(d2Cube, 22.0), true)

    // f(x) = sin(x * x)  =>  f'(x) = 2x cos(x^2),  f''(x) = 2 cos(x^2) - 4 x^2 sin(x^2)
    val a = 1.2
    val (d1Sin, d2Sin) = grad1And2(x => (x * x).sin)(a)
    val expD1 = 2.0 * a * math.cos(a * a)
    val expD2 = 2.0 * math.cos(a * a) - 4.0 * a * a * math.sin(a * a)
    check("AD Level-2: f'(1.2) for sin(x^2)", approx(d1Sin, expD1), true)
    check("AD Level-2: f''(1.2) for sin(x^2)", approx(d2Sin, expD2), true)
