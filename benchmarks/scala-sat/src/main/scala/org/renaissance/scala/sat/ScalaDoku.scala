package org.renaissance.scala.sat

import cafesat.api.FormulaBuilder.and
import cafesat.api.FormulaBuilder.or
import cafesat.api.FormulaBuilder.propVar
import cafesat.api.Solver.solveForSatisfiability
import org.renaissance.Benchmark
import org.renaissance.Benchmark._
import org.renaissance.BenchmarkContext
import org.renaissance.BenchmarkResult
import org.renaissance.BenchmarkResult.ValidationException
import org.renaissance.BenchmarkResult.Validators
import org.renaissance.License

object Solver {

  /**
   * Solver takes a sudoku problem as a matrix of optional integers
   * and fills in the missing values to form a correct Sudoku grid.
   */
  def solve(sudoku: Array[Array[Option[Int]]]): Option[Array[Array[Int]]] = {

    /**
     * Each slot on the Sudoku board has `width` associated variables (V0..V_{width-1}),
     * each variable Vi denoting whether the digit (i+1) was chosen for the
     * respective slot.
     */
    val width = sudoku.length
    val widthBase = math.sqrt(width).toInt

    require(widthBase > 1 && (widthBase * widthBase) == width)
    require(sudoku.forall(row => row.length == width))

    val vars = sudoku.map(row => row.map(_ => Array.fill(width)(propVar())))

    /**
     * There should be at least one digit chosen for each sudoku slot.
     */
    val onePerEntry = vars.flatMap(row => row.map(vs => or(vs.toIndexedSeq: _*)))

    /**
     * There must be at most one of any digit in each widthBase×widthBase box.
     * Here, `k` is the digit, `i` and `j` are the box coordinates, and
     * `r1`/`r2` are distinct rows within the box (r2 > r1), with `c1`/`c2`
     * ranging over all column combinations within the box.
     * Same-row pairs within a box are already covered by uniqueInRows.
     */
    val uniqueInGrid = for {
      k <- 0 to width - 1
      i <- 0 to widthBase - 1
      j <- 0 to widthBase - 1
      r1 <- 0 to widthBase - 1
      c1 <- 0 to widthBase - 1
      c2 <- 0 to widthBase - 1
      r2 <- r1 + 1 to widthBase - 1
      if c1 != c2
    } yield !vars(widthBase * i + r1)(widthBase * j + c1)(k) ||
      !vars(widthBase * i + r2)(widthBase * j + c2)(k)

    /**
     * In each column, each digit appears at most once.
     */
    val uniqueInColumns = for {
      c <- 0 to width - 1
      k <- 0 to width - 1
      r1 <- 0 to width - 2;
      r2 <- r1 + 1 to width - 1
    } yield !vars(r1)(c)(k) || !vars(r2)(c)(k)

    /**
     * In each row, each digit appears at most once.
     */
    val uniqueInRows = for {
      r <- 0 to width - 1
      k <- 0 to width - 1
      c1 <- 0 to width - 2;
      c2 <- c1 + 1 to width - 1
    } yield !vars(r)(c1)(k) || !vars(r)(c2)(k)

    /**
     * Each cell contains at most one digit.
     */
    val atMostOnePerCell = for {
      r <- 0 to width - 1
      c <- 0 to width - 1
      k1 <- 0 to width - 2;
      k2 <- k1 + 1 to width - 1
    } yield !vars(r)(c)(k1) || !vars(r)(c)(k2)

    /**
     * Fix each pre-filled cell to its given digit.
     */
    val forcedEntries = for {
      r <- 0 to width - 1
      c <- 0 to width - 1
      if sudoku(r)(c).isDefined
    } yield or(vars(r)(c)(sudoku(r)(c).get - 1))

    /**
     * All constraints for a sudoku problem.
     */
    val allConstraints = onePerEntry ++ atMostOnePerCell ++ uniqueInColumns ++ uniqueInRows ++
      uniqueInGrid ++ forcedEntries

    /**
     * The whole grid should Satisfy all constraints.
     */
    solveForSatisfiability(and(allConstraints.toIndexedSeq: _*))
      .map(model => vars.map(row => row.map(vs => vs.indexWhere(v => model(v)) + 1)))
  }

}

class Generator(val widthBase: Int) {
  require(widthBase > 1, "widthBase must be greater than 1")

  val width: Int = widthBase * widthBase

  private def unusedInBox(r: Int, c: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    val boxR = r / widthBase * widthBase
    val boxC = c / widthBase * widthBase

    var output = (1 to width).toSet
    for (r <- boxR until boxR + widthBase; c <- boxC until boxC + widthBase) {
      output -= sudoku(r)(c).getOrElse(0)
    }

    output
  }

  private def unusedInRow(r: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    var output = (1 to width).toSet
    for (c <- 0 until width) {
      output -= sudoku(r)(c).getOrElse(0)
    }

    output
  }

  private def unusedInCol(c: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    var output = (1 to width).toSet
    for (r <- 0 until width) {
      output -= sudoku(r)(c).getOrElse(0)
    }

    output
  }

  /*
   * Generator of sudoku
   */
  def generate(seed: Int): Array[Array[Int]] = {
    val sudoku = Array.fill[Option[Int]](width, width)(None)
    val rng = new scala.util.Random(seed)

    // Generate the widthBase diagonal blocks with a random permutation each
    for (b <- 0 until width by widthBase) {
      val nums = rng.shuffle((1 to width).toList)
      var idx = 0
      for (r <- b until b + widthBase; c <- b until b + widthBase) {
        sudoku(r)(c) = Some(nums(idx))
        idx += 1
      }
    }

    // Fill remaining cells using backtracking
    def fill(cells: List[(Int, Int)]): Boolean =
      cells match {
        case Nil => true
        case (r, c) :: rest =>
          val candidates = rng.shuffle(
            (unusedInBox(r, c, sudoku) & unusedInRow(r, sudoku) & unusedInCol(c, sudoku)).toList
          )
          candidates.exists { v =>
            sudoku(r)(c) = Some(v)
            if (fill(rest)) true
            else { sudoku(r)(c) = None; false }
          }
      }

    val emptyCells = (
      for {
        r <- 0 until width
        c <- 0 until width
        if sudoku(r)(c).isEmpty
      } yield (r, c)
    ).toList

    if (!fill(emptyCells)) {
      return generate(seed + 1)
    }

    sudoku.map(_.map(_.get))
  }

  def punchHoles(
    filledGrid: Array[Array[Int]],
    holeCount: Int,
    seed: Int
  ): Array[Array[Option[Int]]] = {
    val rng = new scala.util.Random(seed)
    val puzzle = filledGrid.map(_.map(v => Some(v): Option[Int]))
    var remainingHoles = holeCount
    while (remainingHoles > 0) {
      val r = rng.nextInt(this.width)
      val c = rng.nextInt(this.width)
      if (puzzle(r)(c).isDefined) {
        puzzle(r)(c) = None
        remainingHoles -= 1
      }
    }
    puzzle
  }
}

@Name("scala-doku")
@Group("scala")
@Group("scala-sat")
@Summary("Solves Sudoku Puzzles using Scala collections.")
@Licenses(Array(License.MIT))
@Repetitions(20)
@Parameter(name = "width_base", defaultValue = "3")
@Configuration(name = "test")
@Configuration(name = "jmh")
final class ScalaDoku extends Benchmark {
  private var generator: Generator = _

  private var puzzleSolved: Array[Array[Int]] = _
  private var puzzleWithAFewHoles: Array[Array[Option[Int]]] = _
  private var puzzleWithOneHole: Array[Array[Option[Int]]] = _

  private val SEED = 42

  override def setUpBeforeAll(c: BenchmarkContext): Unit = {
    generator = new Generator(c.parameter("width_base").toInteger)
    puzzleSolved = generator.generate(SEED)
    puzzleWithOneHole = generator.punchHoles(puzzleSolved, 1, SEED)
    puzzleWithAFewHoles = generator.punchHoles(puzzleSolved, 3, SEED)
  }

  override def run(c: BenchmarkContext): BenchmarkResult = {
    Validators.compound(
      new DokuResult(Solver.solve(puzzleWithAFewHoles), puzzleSolved),
      new DokuResult(Solver.solve(puzzleWithOneHole), puzzleSolved)
    )
  }

  final class DokuResult(actual: Option[Array[Array[Int]]], expected: Array[Array[Int]])
    extends BenchmarkResult {

    override def validate(): Unit = {
      if (actual.isEmpty) {
        throw new ValidationException("Result array does not exist.")
      }

      for ((expectedSlice, index) <- expected.zipWithIndex) {
        val actualSlice = actual.get(index)
        if (!expectedSlice.sameElements(actualSlice)) {
          throw new ValidationException(
            s"Result row $index does not match the expected solution: actual ${actualSlice.toSeq}, expected ${expectedSlice.toSeq}"
          )
        }
      }
    }
  }

}
