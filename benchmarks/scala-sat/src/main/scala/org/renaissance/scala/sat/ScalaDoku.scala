package org.renaissance.scala.sat

import org.renaissance.Benchmark
import org.renaissance.Benchmark._
import org.renaissance.BenchmarkContext
import org.renaissance.BenchmarkResult
import org.renaissance.BenchmarkResult.ValidationException
import org.renaissance.BenchmarkResult.Validators
import org.renaissance.License

@Name("scala-doku")
@Group("scala-sat")
@Group("scala") // With Scala 3, the primary group goes last.
@Summary("Solves Sudoku Puzzles using CafeSAT solver.")
@Licenses(Array(License.MIT))
@Repetitions(20)
@Parameter(
  name = "puzzles",
  //
  // How long a puzzle takes to solve depends on which cells are punched out, not
  // only on how many. A few more holes can turn a puzzle solved in milliseconds
  // into one that takes minutes. Similarly, generating a solved grid can take
  // minutes for some seeds (values 18, 38, 60, 63, 69, 141, 149, 198, 390 and
  // 405 generate grids with box widths from 3 to 6 within half a second).
  //
  // Each row describes one puzzle, so that the repetition time can be tuned
  // more easily by tweaking a single puzzle without affecting the others.
  //
  defaultValue = "box_width,hole_count,seed;" +
    "4,160,198;" +
    "4,190,405;" +
    "5,305,18;" +
    "5,310,149;" +
    "5,310,405;" +
    "5,315,38;" +
    "5,315,60;" +
    "5,320,141;" +
    "6,550,141;" +
    "6,550,405",
  summary = "Puzzles to be solved in each repetition. Generated from their seeds on startup."
)
@Configuration(
  name = "test",
  settings = Array("puzzles = box_width,hole_count,seed; 3,40,18")
)
@Configuration(name = "jmh")
final class ScalaDoku extends Benchmark {
  private var puzzles: Seq[Array[Array[Option[Int]]]] = _

  override def setUpBeforeAll(c: BenchmarkContext): Unit = {
    import scala.jdk.CollectionConverters.ListHasAsScala

    puzzles = c
      .parameter("puzzles")
      .toCsvRows(row =>
        Generator.puzzle(
          row.get("box_width").toInt,
          row.get("hole_count").toInt,
          row.get("seed").toLong
        )
      )
      .asScala
      .toSeq
  }

  override def run(c: BenchmarkContext): BenchmarkResult = {
    Validators.compound(
      puzzles.map(puzzle => new DokuResult(Solver.solve(puzzle), puzzle)): _*
    )
  }

  /**
   * Validates a solved sudoku against the Sudoku rules rather than against
   * one specific pre-computed solution. An underconstrained puzzle can have
   * more than one valid completion, and any of them is a correct answer.
   */
  private final class DokuResult(
    actual: Option[Array[Array[Int]]],
    puzzle: Array[Array[Option[Int]]]
  ) extends BenchmarkResult {

    private val boxWidth = math.sqrt(puzzle.length).toInt

    private val sudoku = new Sudoku(boxWidth)

    private val width = sudoku.width

    private def isPermutation(values: Seq[Int]): Boolean =
      values.sorted == (1 to width)

    /** Row, column or box not a permutation of 1..width, if any. */
    private def findInvalidUnit(solution: Array[Array[Int]]): Option[String] = {
      val namedUnits =
        sudoku.rows.zipWithIndex.map { case (cells, row) => (s"Row $row", cells) } ++
          sudoku.columns.zipWithIndex.map { case (cells, col) => (s"Column $col", cells) } ++
          sudoku.boxes.zipWithIndex.map {
            case (cells, box) => (s"Box (${box / boxWidth}, ${box % boxWidth})", cells)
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
