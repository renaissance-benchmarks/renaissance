package org.renaissance.scala.sat

import org.renaissance.Benchmark
import org.renaissance.Benchmark._
import org.renaissance.BenchmarkContext
import org.renaissance.BenchmarkResult
import org.renaissance.BenchmarkResult.ValidationException
import org.renaissance.BenchmarkResult.Validators
import org.renaissance.License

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
      new DokuResult(
        Solver.solve(puzzleWithAFewHoles),
        puzzleWithAFewHoles,
        generator.widthBase
      ),
      new DokuResult(Solver.solve(puzzleWithOneHole), puzzleWithOneHole, generator.widthBase)
    )
  }

  /**
   * Validates a solved sudoku against the Sudoku rules rather than against
   * one specific pre-computed solution. An underconstrained puzzle can have
   * more than one valid completion, and any of them is a correct answer.
   */
  private final class DokuResult(
    actual: Option[Array[Array[Int]]],
    puzzle: Array[Array[Option[Int]]],
    widthBase: Int
  ) extends BenchmarkResult {

    private val sudoku = new Sudoku(widthBase)

    private val width = sudoku.width

    private def isPermutation(values: Seq[Int]): Boolean =
      values.sorted == (1 to width)

    /** Row, column or box not a permutation of 1..width, if any. */
    private def findInvalidUnit(solution: Array[Array[Int]]): Option[String] = {
      val namedUnits =
        sudoku.rows.zipWithIndex.map { case (cells, row) => (s"Row $row", cells) } ++
          sudoku.columns.zipWithIndex.map { case (cells, col) => (s"Column $col", cells) } ++
          sudoku.boxes.zipWithIndex.map {
            case (cells, box) => (s"Box (${box / widthBase}, ${box % widthBase})", cells)
          }

      namedUnits.iterator
        .map {
          case (name, cells) => (name, cells.map { case (row, col) => solution(row)(col) })
        }
        .find { case (_, values) => !isPermutation(values) }
        .map {
          case (name, values) => s"$name is not a permutation of 1..$width: $values"
        }
    }

    /** Given (pre-filled) cell whose value changed in the solution, if any. */
    private def findChangedGiven(solution: Array[Array[Int]]): Option[String] =
      (for {
        (r, c) <- sudoku.cells
        givenValue <- puzzle(r)(c)
        if solution(r)(c) != givenValue
      } yield s"Given cell ($r, $c) changed from $givenValue to ${solution(r)(c)}").headOption

    override def validate(): Unit = {
      val failure = actual match {
        case None => Some("Result array does not exist.")
        case Some(solution) =>
          findInvalidUnit(solution)
            .orElse(findChangedGiven(solution))
      }
      failure.foreach(message => throw new ValidationException(message))
    }
  }

}
