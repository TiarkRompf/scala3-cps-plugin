package cpstests

import scala.util.Random
import cps.*

/** Direct-style Probabilistic Programming (PPL) using delimited continuations:
 *   1. Exact Discrete Enumeration (multi-shot weighted CPS):
 *      - Sprinkler / Rain / Wet Grass Bayesian network
 *      - Medical test base-rate fallacy
 *      - Monty Hall problem (Switch = 2/3 vs Stay = 1/3)
 *      - Conditioned bounded `while` loop
 *   2. Importance Sampling (Likelihood Weighting):
 *      - Continuous Normal-Normal conjugate model verified against analytic posterior
 *   3. Sequential Monte Carlo (SMC / Particle Filtering):
 *      - Direct-style 1D Linear-Gaussian Hidden Markov Model written as an imperative
 *        `while` loop, where `score` suspends via `shift` and the SMC driver performs
 *        systematic multi-shot resampling at every timestep, verified against the
 *        exact closed-form Kalman filter!
 */
object PplTests:

  // ===========================================================================
  // 1. Exact Discrete Enumeration Engine (Multi-Shot Weighted CPS)
  // ===========================================================================

  private type Dist[R] = List[(R, Double)]

  private def categorical[R, A](weighted: List[(A, Double)]): CPS[Dist[R], A] =
    shift[Dist[R], A] { k =>
      weighted.flatMap { (a, p) =>
        if p <= 0.0 then Nil
        else k(a).map((r, w) => (r, p * w))
      }
    }

  private def bernoulli[R](p: Double): CPS[Dist[R], Boolean] =
    categorical(List((true, p), (false, 1.0 - p)))

  private def uniformDiscrete[R, A](xs: List[A]): CPS[Dist[R], A] =
    val p = 1.0 / xs.length.toDouble
    categorical(xs.map(x => (x, p)))

  private def factor[R](weight: Double): CPS[Dist[R], Unit] =
    if weight <= 0.0 then shift[Dist[R], Unit](_ => Nil)
    else shift[Dist[R], Unit](k => k(()).map((r, w) => (r, w * weight)))

  private def observe[R](cond: Boolean): CPS[Dist[R], Unit] =
    if cond then () else shift[Dist[R], Unit](_ => Nil)

  private def inferExact[R](model: => CPS[Dist[R], R]): Map[R, Double] =
    val raw = reset[Dist[R], Dist[R]] { List((model, 1.0)) }
    val grouped = raw.groupMapReduce(_._1)(_._2)(_ + _)
    val total = grouped.values.sum
    grouped.view.mapValues(_ / total).toMap

  // ===========================================================================
  // 2. Importance Sampling Engine (Continuous Likelihood Weighting)
  // ===========================================================================

  private type IsM[R] = (Random, Double) => (R, Double)

  private val LogSqrt2Pi = 0.5 * math.log(2.0 * math.Pi)

  private def normalLogPdf(x: Double, mu: Double, sigma: Double): Double =
    val z = (x - mu) / sigma
    -0.5 * z * z - math.log(sigma) - LogSqrt2Pi

  private def sampleNormalIS[R](mu: Double, sigma: Double): CPS[IsM[R], Double] =
    shift[IsM[R], Double](k => (rng, lw) => k(mu + sigma * rng.nextGaussian())(rng, lw))

  private def scoreIS[R](logW: Double): CPS[IsM[R], Unit] =
    shift[IsM[R], Unit](k => (rng, lw) => k(())(rng, lw + logW))

  private def importanceMean(numParticles: Int, seed: Long)(model: => CPS[IsM[Double], Double]): Double =
    val rng = new Random(seed)
    val vals = new Array[Double](numParticles)
    val logWs = new Array[Double](numParticles)
    var maxLw = Double.NegativeInfinity
    var i = 0
    while i < numParticles do
      val (v, lw) = reset[IsM[Double], IsM[Double]] {
        val r = model
        (_: Random, accLw: Double) => (r, accLw)
      }(rng, 0.0)
      vals(i) = v
      logWs(i) = lw
      if lw > maxLw then maxLw = lw
      i += 1
    var wSum = 0.0
    var weightedSum = 0.0
    i = 0
    while i < numParticles do
      val w = math.exp(logWs(i) - maxLw)
      wSum += w
      weightedSum += w * vals(i)
      i += 1
    weightedSum / wSum

  // ===========================================================================
  // 3. Sequential Monte Carlo (SMC / Multi-Shot Particle Filter)
  // ===========================================================================

  private enum Particle[+R]:
    case Done(value: R)
    case Checkpoint(logWeight: Double, cont: Random => Particle[R])

  private type SmcM[R] = Random => Particle[R]

  private def sampleNormalSmc[R](mu: Double, sigma: Double): CPS[SmcM[R], Double] =
    shift[SmcM[R], Double](k => rng => k(mu + sigma * rng.nextGaussian())(rng))

  /** Suspend the particle at a scoring checkpoint so the SMC driver can resample
   *  and clone high-weight continuations via multi-shot invocation of `k`.
   */
  private def scoreSmc[R](logWeight: Double): CPS[SmcM[R], Unit] =
    shift[SmcM[R], Unit](k => _ => Particle.Checkpoint(logWeight, rng => k(())(rng)))

  private def runSmcMean(numParticles: Int, seed: Long)(model: => CPS[SmcM[Double], Double]): Double =
    val rng = new Random(seed)
    // Start all particles up to their first checkpoint (or Done)
    var particles = Array.fill(numParticles) {
      reset[SmcM[Double], SmcM[Double]] {
        val r = model
        (_: Random) => Particle.Done(r)
      }(rng)
    }

    // Advance in lockstep across checkpoints with systematic multi-shot resampling
    var allDone = particles.forall(_.isInstanceOf[Particle.Done[?]])
    while !allDone do
      val logWs = new Array[Double](numParticles)
      var maxLw = Double.NegativeInfinity
      var i = 0
      while i < numParticles do
        val lw = particles(i) match
          case Particle.Checkpoint(w, _) => w
          case Particle.Done(_)          => 0.0
        logWs(i) = lw
        if lw > maxLw then maxLw = lw
        i += 1

      // Normalize weights and build CDF
      val cdf = new Array[Double](numParticles)
      var sumW = 0.0
      i = 0
      while i < numParticles do
        sumW += math.exp(logWs(i) - maxLw)
        cdf(i) = sumW
        i += 1

      // Systematic resampling: duplicate high-weight continuations via multi-shot `cont(rng)`
      val nextParticles = new Array[Particle[Double]](numParticles)
      val step = sumW / numParticles.toDouble
      val u0 = rng.nextDouble() * step
      var anc = 0
      var j = 0
      while j < numParticles do
        val target = u0 + j * step
        while anc < numParticles - 1 && cdf(anc) < target do
          anc += 1
        nextParticles(j) = particles(anc) match
          case Particle.Checkpoint(_, cont) => cont(rng) // multi-shot continuation cloning!
          case done: Particle.Done[Double]  => done
        j += 1

      particles = nextParticles
      allDone = particles.forall(_.isInstanceOf[Particle.Done[?]])

    var total = 0.0
    var i = 0
    while i < numParticles do
      particles(i) match
        case Particle.Done(v) => total += v
        case _                => ()
      i += 1
    total / numParticles.toDouble

  /** Exact closed-form 1D Kalman filter posterior mean for comparison with SMC. */
  private def exactKalmanMean(
      initMean: Double,
      initVar: Double,
      drift: Double,
      procVar: Double,
      obsVar: Double,
      observations: List[Double]
  ): Double =
    var m = initMean
    var v = initVar
    var rem = observations
    while rem.nonEmpty do
      val y = rem.head
      // Predict
      val mPred = m + drift
      val vPred = v + procVar
      // Update
      val gain = vPred / (vPred + obsVar)
      m = mPred + gain * (y - mPred)
      v = (1.0 - gain) * vPred
      rem = rem.tail
    m

  private def approxEq(actual: Double, expected: Double, tol: Double): Boolean =
    math.abs(actual - expected) <= tol

  def runAll(check: [A] => (String, A, A) => Unit): Unit =

    // =========================================================================
    // 1. Exact Discrete Enumeration Benchmarks
    // =========================================================================

    // 1a. Sprinkler / Rain / Wet Grass Bayes Net
    val wetGrassPost = inferExact[Boolean] {
      val rain = bernoulli(0.2)
      val sprinkler = bernoulli(if rain then 0.01 else 0.4)
      val wetProb = (sprinkler, rain) match
        case (true, true)   => 0.99
        case (true, false)  => 0.90
        case (false, true)  => 0.80
        case (false, false) => 0.0
      val wet = bernoulli(wetProb)
      observe(wet)
      rain
    }
    val expectedRainGivenWet = 0.16038 / 0.44838
    check(
      "PPL Exact (Wet Grass): P(Rain | Wet) == 0.16038 / 0.44838",
      approxEq(wetGrassPost(true), expectedRainGivenWet, 1e-12),
      true
    )

    // 1b. Medical Test (Base-Rate Fallacy)
    val diseasePost = inferExact[Boolean] {
      val hasDisease = bernoulli(0.01)
      val positive = bernoulli(if hasDisease then 0.99 else 0.05)
      observe(positive)
      hasDisease
    }
    check(
      "PPL Exact (Base-Rate): P(Disease | Positive) == 1/6",
      approxEq(diseasePost(true), 1.0 / 6.0, 1e-12),
      true
    )

    // 1c. Monty Hall Problem (Switch vs. Stay)
    def montyHall(switchDoor: Boolean): Map[Boolean, Double] = inferExact[Boolean] {
      val doors = List(0, 1, 2)
      val prize = uniformDiscrete(doors)
      val choice = 0
      val montyOptions = doors.filter(d => d != prize && d != choice)
      val opened = uniformDiscrete(montyOptions)
      val finalChoice =
        if switchDoor then doors.find(d => d != choice && d != opened).get
        else choice
      finalChoice == prize
    }
    check("PPL Exact (Monty Hall): P(Win | Switch) == 2/3", approxEq(montyHall(true)(true), 2.0 / 3.0, 1e-12), true)
    check("PPL Exact (Monty Hall): P(Win | Stay) == 1/3", approxEq(montyHall(false)(true), 1.0 / 3.0, 1e-12), true)

    // 1d. Conditioned bounded geometric loop (using immutable loop state for multi-shot safety)
    def geomLoop(flips: Int): CPS[Dist[Int], Int] =
      if flips >= 4 then flips
      else if bernoulli(0.5) then flips + 1
      else geomLoop(flips + 1)

    val geomPost = inferExact[Int] {
      val n = geomLoop(0)
      observe(n >= 2)
      n
    }
    check(
      "PPL Exact (geometric loop): P(flips == 2, 3, 4 | flips >= 2) == (0.5, 0.25, 0.25)",
      approxEq(geomPost(2), 0.5, 1e-12) &&
        approxEq(geomPost(3), 0.25, 1e-12) &&
        approxEq(geomPost(4), 0.25, 1e-12),
      true
    )

    // 1e. Soft conditioning with `factor`
    val softPost = inferExact[Int] {
      val x = uniformDiscrete(List(1, 2, 3))
      factor(x.toDouble)
      x
    }
    check(
      "PPL Exact (`factor`): P(x=3) == 3/6 = 0.5",
      approxEq(softPost(3), 0.5, 1e-12) && approxEq(softPost(1), 1.0 / 6.0, 1e-12),
      true
    )

    // =========================================================================
    // 2. Importance Sampling: Normal-Normal Conjugate Posterior
    // =========================================================================
    val data = List(2.0, 2.5, 1.5, 2.0) // exact posterior mean = 8.0 / (1 + 4) = 1.6
    val isEst = importanceMean(numParticles = 4000, seed = 42L) {
      val mu = sampleNormalIS(0.0, 1.0)
      var rem = data
      while rem.nonEmpty do
        scoreIS(normalLogPdf(rem.head, mu, 1.0))
        rem = rem.tail
      mu
    }
    check(
      s"PPL Importance Sampling (Normal-Normal): est=${f"$isEst%.4f"} ≈ exact 1.6000",
      approxEq(isEst, 1.6, 0.05),
      true
    )

    // =========================================================================
    // 3. Sequential Monte Carlo (SMC / Particle Filter) over `while` HMM
    // =========================================================================
    val drift = 1.0
    val procSigma = 0.5
    val obsSigma = 0.8
    // Synthetic observations around a hidden state moving ~1.0 per step
    val observations = List(1.2, 1.8, 3.3, 4.1, 4.7, 6.2, 6.9, 8.1, 9.2, 9.8)
    val kalmanExact = exactKalmanMean(
      initMean = 0.0,
      initVar = 1.0,
      drift = drift,
      procVar = procSigma * procSigma,
      obsVar = obsSigma * obsSigma,
      observations = observations
    )

    // Direct-style recursive HMM so each multi-shot resampled continuation owns
    // immutable `(x, rem)` state rather than aliasing a shared mutable `var`.
    def hmmStep(x: Double, rem: List[Double]): CPS[SmcM[Double], Double] = rem match
      case Nil => x
      case y :: rest =>
        val xNext = x + drift + sampleNormalSmc(0.0, procSigma)
        scoreSmc(normalLogPdf(y, xNext, obsSigma))
        hmmStep(xNext, rest)

    val smcEst = runSmcMean(numParticles = 800, seed = 123L) {
      val x0 = sampleNormalSmc(0.0, 1.0)
      hmmStep(x0, observations)
    }
    check(
      s"PPL SMC Particle Filter (multi-shot HMM): smc=${f"$smcEst%.4f"} ≈ Kalman=${f"$kalmanExact%.4f"}",
      approxEq(smcEst, kalmanExact, 0.15),
      true
    )
