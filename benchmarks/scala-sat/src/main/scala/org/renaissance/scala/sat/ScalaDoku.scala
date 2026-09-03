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
