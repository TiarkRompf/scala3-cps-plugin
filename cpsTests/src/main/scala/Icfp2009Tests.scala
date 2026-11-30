package cpstests

import scala.collection.mutable
import scala.collection.mutable.ListBuffer
import cps.*

/** Classic examples from Rompf, Maier & Odersky (ICFP 2009),
 *  "Implementing First-Class Polymorphic Delimited Continuations by a
 *  Type-Directed Selective CPS-Transform", plus Danvy-Filinski hierarchy
 *  code-generation examples.
 */
object Icfp2009Tests:

  // -------------------------------------------------------------------------
  // 1. Tree traversal inverted to a lazy Iterator & same-fringe (ICFP '09 §2.2)
  // -------------------------------------------------------------------------

  enum Tree[+A]:
    case Leaf(v: A)
    case Node(l: Tree[A], r: Tree[A])

  sealed trait Step[+A]
  case object Done extends Step[Nothing]
  final case class Yield[A](head: A, next: () => Step[A]) extends Step[A]

  def emit[A](x: A): CPS[Step[A], Unit] =
    shift(k => Yield(x, () => k(())))

  def walk[A](t: Tree[A], visited: ListBuffer[A]): CPS[Step[A], Unit] = t match
    case Tree.Leaf(v) =>
      visited += v
      emit(v)
    case Tree.Node(l, r) =>
      walk(l, visited)
      walk(r, visited)

  def treeIterator[A](t: Tree[A], visited: ListBuffer[A]): Iterator[A] =
    new Iterator[A]:
      private var thunk: () => Step[A] = () => reset { walk(t, visited); Done }
      private var cached: Step[A] | Null = null
      private def step(): Step[A] =
        if cached == null then cached = thunk()
        cached.asInstanceOf[Step[A]]
      def hasNext: Boolean = step() != Done
      def next(): A = step() match
        case Yield(h, k) =>
          thunk = k
          cached = null
          h
        case Done =>
          throw new NoSuchElementException("empty tree iterator")

  def sameFringe[A](t1: Tree[A], t2: Tree[A], v1: ListBuffer[A], v2: ListBuffer[A]): Boolean =
    val it1 = treeIterator(t1, v1)
    val it2 = treeIterator(t2, v2)
    while it1.hasNext && it2.hasNext do
      if it1.next() != it2.next() then return false
    !it1.hasNext && !it2.hasNext

  // -------------------------------------------------------------------------
  // 2. Nondeterminism & backtracking (choose / fail / Pythagorean triples)
  // -------------------------------------------------------------------------

  def choose[A, B](xs: List[A]): CPS[List[B], A] =
    shift(k => xs.flatMap(k))

  def fail[B]: CPS[List[B], Nothing] =
    shift(_ => Nil)

  def pythagorean(n: Int): List[(Int, Int, Int)] = reset {
    val a = choose((1 to n).toList)
    val b = choose((a to n).toList)
    val c = choose((b to n).toList)
    if a * a + b * b == c * c then List((a, b, c))
    else fail
  }

  // -------------------------------------------------------------------------
  // 3. Cooperative scheduler & async callback-to-direct-style (ICFP '09 §2.1)
  // -------------------------------------------------------------------------

  class Scheduler:
    private val queue = new mutable.Queue[() => Unit]
    def yieldNow(): CPS[Unit, Unit] = shift(k => queue.enqueue(() => k(())))
    def spawn(body: CPS[Unit, Unit]): Unit = queue.enqueue(() => reset(body))
    def runAll(): Unit =
      while queue.nonEmpty do
        queue.dequeue()()

  // Simulated async callback API
  class AsyncService:
    private val pending = new mutable.Queue[() => Unit]
    def fetchAsync(id: Int)(cb: String => Unit): Unit =
      pending.enqueue(() => cb(s"item#$id"))
    def awaitFetch(id: Int): CPS[Unit, String] =
      shift(k => fetchAsync(id)(k))
    def drain(): Unit =
      while pending.nonEmpty do
        pending.dequeue()()

  // -------------------------------------------------------------------------
  // 4. Polymorphic higher-order CPS combinators (ICFP '09 §3–§4)
  //    Including right-associative `::` evaluation order!
  // -------------------------------------------------------------------------

  def mapCps[M, A, B](xs: List[A])(f: A => CPS[M, B]): CPS[M, List[B]] = xs match
    case Nil    => Nil
    case h :: t => f(h) :: mapCps(t)(f)

  def foldLeftCps[M, A, B](xs: List[A], z: B)(f: (B, A) => CPS[M, B]): CPS[M, B] = xs match
    case Nil    => z
    case h :: t => foldLeftCps(t, f(z, h))(f)

  // -------------------------------------------------------------------------
  // 5. Filinski's Monadic Reflection: Option & Either short-circuiting
  // -------------------------------------------------------------------------

  def reflectOpt[A, B](opt: Option[A]): CPS[Option[B], A] =
    shift(k => opt.flatMap(k))

  def reflectEither[E, A, B](e: Either[E, A]): CPS[Either[E, B], A] =
    shift(k => e.flatMap(k))

  // -------------------------------------------------------------------------
  // 6. State monad via delimited continuations (get / put)
  // -------------------------------------------------------------------------

  type StateAns[S, R] = S => (S, R)

  def getS[S, R]: CPS[StateAns[S, R], S] =
    shift(k => s => k(s)(s))

  def putS[S, R](s: S): CPS[StateAns[S, R], Unit] =
    shift(k => _ => k(())(s))

  def runState[S, R](init: S)(body: CPS[StateAns[S, R], R]): (S, R) =
    body.run(r => s => (s, r))(init)

  // -------------------------------------------------------------------------
  // 7. ANF let-insertion & Level-2 loop/lambda-invariant code motion
  //    (Danvy & Filinski 1990 / ICFP '09)
  // -------------------------------------------------------------------------

  enum Exp:
    case Lit(n: Int)
    case Var(name: String)
    case Add(l: Exp, r: Exp)
    case Let(name: String, rhs: Exp, body: Exp)
    case Lam(param: String, body: Exp)

  def letBind(name: String, rhs: Exp): CPS[Exp, Exp] =
    shift(k => Exp.Let(name, rhs, k(Exp.Var(name))))

  // -------------------------------------------------------------------------
  // Test runner
  // -------------------------------------------------------------------------

  def runAll(check: [A] => (String, A, A) => Unit): Unit =
    // Basic ICFP '09 arithmetic
    check("ICFP09: 1 + reset { 2 * shift(k => k(k(10))) }",
      1 + reset { 2 * shift(k => k(k(10))) }, 41)

    check("ICFP09: reset[Int, Int] { shift(k => 1 + k(10)) + 2 }",
      reset[Int, Int] { shift(k => 1 + k(10)) + 2 }, 13)

    check("ICFP09: reset[Int, Int] { val x = shift(k => k(10) + 1); x * 2 }",
      reset[Int, Int] { val x = shift(k => k(10) + 1); x * 2 }, 21)

    // Tree iterator & lazy same-fringe
    import Tree.*
    val t1 = Node(Node(Leaf(1), Leaf(2)), Node(Leaf(3), Leaf(4)))
    val t2 = Node(Leaf(1), Node(Leaf(2), Node(Leaf(3), Leaf(4))))
    val t3 = Node(Leaf(1), Node(Leaf(99), Node(Leaf(3), Leaf(4))))

    val v1, v2 = new ListBuffer[Int]
    check("ICFP09: sameFringe equal trees", sameFringe(t1, t2, v1, v2), true)
    check("ICFP09: sameFringe equal visits all", v1.toList, List(1, 2, 3, 4))

    val v3, v4 = new ListBuffer[Int]
    check("ICFP09: sameFringe unequal trees", sameFringe(t1, t3, v3, v4), false)
    // Must stop lazily after seeing mismatch at element 2 (never visits 3 or 4!)
    check("ICFP09: sameFringe stops lazily on t1", v3.toList, List(1, 2))
    check("ICFP09: sameFringe stops lazily on t3", v4.toList, List(1, 99))

    // Nondeterminism: Pythagorean triples
    check("ICFP09: pythagorean(15)",
      pythagorean(15),
      List((3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)))

    // Cooperative multitasking scheduler
    val sched = new Scheduler
    val schedLog = new ListBuffer[String]
    sched.spawn {
      schedLog += "A1"
      sched.yieldNow()
      schedLog += "A2"
      sched.yieldNow()
      schedLog += "A3"
    }
    sched.spawn {
      schedLog += "B1"
      sched.yieldNow()
      schedLog += "B2"
      sched.yieldNow()
      schedLog += "B3"
    }
    sched.runAll()
    check("ICFP09: cooperative scheduler interleaving",
      schedLog.toList,
      List("A1", "B1", "A2", "B2", "A3", "B3"))

    // Async callback-to-direct-style
    val svc = new AsyncService
    var asyncRes = ""
    reset {
      val a = svc.awaitFetch(1)
      val b = svc.awaitFetch(2)
      asyncRes = s"$a + $b"
    }
    check("ICFP09: async pending before drain", asyncRes, "")
    svc.drain()
    check("ICFP09: async completed after drain", asyncRes, "item#1 + item#2")

    // Polymorphic mapCps (verifying left-to-right `::` order!) & foldLeftCps
    val mapLog = new ListBuffer[Int]
    val mapped = reset {
      mapCps(List(1, 2, 3)) { x =>
        shift[List[Int], Int] { k =>
          mapLog += x
          k(x * 10)
        }
      }
    }
    check("ICFP09: mapCps result", mapped, List(10, 20, 30))
    check("ICFP09: mapCps left-to-right :: order", mapLog.toList, List(1, 2, 3))

    // mapCps with nondeterminism (Cartesian-like expansion of each element!)
    val nondetMap: List[List[Int]] = reset {
      val ys = mapCps(List(1, 2))(x => choose(List(x, -x)))
      List(ys)
    }
    check("ICFP09: mapCps + choose nondeterminism",
      nondetMap,
      List(List(1, 2), List(1, -2), List(-1, 2), List(-1, -2)))

    // foldLeftCps with early abort on 0
    val foldLog = new ListBuffer[Int]
    val foldRes: Int = reset {
      foldLeftCps(List(2, 3, 0, 5), 1) { (acc, x) =>
        foldLog += x
        if x == 0 then shift(_ => -1)
        else shiftUnit(acc * x)
      }
    }
    check("ICFP09: foldLeftCps early abort", foldRes, -1)
    check("ICFP09: foldLeftCps stops at 0", foldLog.toList, List(2, 3, 0))

    // Filinski monadic reflection: Option & Either
    val optLog = new ListBuffer[String]
    def optProg(o1: Option[Int], o2: Option[Int]): Option[Int] = reset {
      val x = reflectOpt(o1)
      optLog += s"got x=$x"
      val y = reflectOpt(o2)
      optLog += s"got y=$y"
      Some(x + y)
    }
    check("ICFP09: Option reflection Some/Some", optProg(Some(10), Some(20)), Some(30))
    check("ICFP09: Option reflection Some/Some log", optLog.toList, List("got x=10", "got y=20"))
    optLog.clear()
    check("ICFP09: Option reflection None short-circuit", optProg(None, Some(20)), None)
    check("ICFP09: Option reflection None skips rest", optLog.toList, Nil)

    def eitherProg(e1: Either[String, Int], e2: Either[String, Int]): Either[String, Int] = reset {
      val x = reflectEither(e1)
      val y = reflectEither(e2)
      Right(x * y)
    }
    check("ICFP09: Either reflection Right", eitherProg(Right(6), Right(7)), Right(42))
    check("ICFP09: Either reflection Left", eitherProg(Right(6), Left("boom")), Left("boom"))

    // State monad via delimited continuations
    val stateRes = runState[Int, Int](5) {
      val a = getS
      putS(a + 10)
      val b = getS
      putS(b * 2)
      b + getS
    }
    check("ICFP09: State get/put via shift/reset", stateRes, (30, 45))

    // Level-1 ANF let-insertion
    import Exp.*
    val anf = reset {
      val a = letBind("x", Add(Lit(1), Lit(2)))
      val b = letBind("y", Add(a, Lit(3)))
      Add(a, b)
    }
    check("ICFP09: Level-1 ANF let-insertion",
      anf,
      Let("x", Add(Lit(1), Lit(2)), Let("y", Add(Var("x"), Lit(3)), Add(Var("x"), Var("y")))))

    // Level-2 CPS hierarchy: code-motion hoisting invariant Let OUTSIDE a generated Lam!
    val hoisted = reset {
      val body = reset[CPS[Exp, Exp], Exp] {
        // shift_2: hoists invariant computation outside the lambda
        val inv = letBind("c", Add(Lit(10), Lit(20)))
        // shift_1: binds dependent computation inside the lambda
        val loc = shift(k => Let("t", Add(Var("p"), inv), k(Var("t"))))
        Add(loc, loc)
      }
      Lam("p", body)
    }
    check("ICFP09: Level-2 invariant let-hoisting across Lam",
      hoisted,
      Let("c", Add(Lit(10), Lit(20)),
        Lam("p", Let("t", Add(Var("p"), Var("c")), Add(Var("t"), Var("t"))))))
