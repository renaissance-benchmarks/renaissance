package org.renaissance.scala.sat

import java.util.concurrent.atomic.AtomicReference

/**
 * Prints how long generating and solving puzzles takes, for choosing the rows
 * of the puzzles parameter of the scala-doku benchmark. Each argument is a row
 * `width_base,hole_count,seed`, in which a column can also be a range
 * `from-to` or `from-to:step` that expands to one row per value, so that
 * `5,290-330:5,18` sweeps the hole counts of one grid. Run it with
 * {{{
 * sbt 'scalaSatBenchmarks/Test/runMain org.renaissance.scala.sat.PuzzleTimes 5,290-330:5,18'
 * }}}
 * The times come from the machine running the tool and are only good for
 * comparing rows with each other.
 */
object PuzzleTimes {

  private val limitMillis = 2000L

  private val repetitionCount = 8

  private final case class Row(widthBase: Int, holeCount: Int, seed: Long) {
    override def toString: String = s"$widthBase,$holeCount,$seed"
  }

  def main(args: Array[String]): Unit =
    args.flatMap(rowsOf).foreach(row => println(reportOf(row)))

  private def rowsOf(arg: String): Seq[Row] = {
    val Array(widthBases, holeCounts, seeds) = arg.split(',').map(valuesOf): @unchecked
    for {
      widthBase <- widthBases
      holeCount <- holeCounts
      seed <- seeds
    } yield Row(widthBase.toInt, holeCount.toInt, seed)
  }

  private def valuesOf(column: String): Seq[Long] =
    column.trim.split("[-:]").map(_.toLong) match {
      case Array(value) => Seq(value)
      case Array(from, to) => from to to
      case Array(from, to, step) => from to to by step
    }

  private def reportOf(row: Row): String =
    timed(Generator.puzzle(row.widthBase, row.holeCount, row.seed)) match {
      case None => s"$row  generate > $limitMillis ms"
      case Some((puzzle, generateMillis)) =>
        f"$row  generate $generateMillis%.0f ms  solve ${solveReportOf(puzzle)}"
    }

  //
  // The first solve runs on code that has not been compiled yet, so the median
  // comes from the later solves only.
  //
  private def solveReportOf(puzzle: Array[Array[Option[Int]]]): String =
    timed(Solver.solve(puzzle)) match {
      case None => s"> $limitMillis ms"
      case Some((_, firstMillis)) =>
        val millis = (2 to repetitionCount).flatMap(_ => timed(Solver.solve(puzzle)).map(_._2))
        f"${median(millis)}%.0f ms (first $firstMillis%.0f ms)"
    }

  private def median(values: Seq[Double]): Double =
    values.sorted.apply(values.size / 2)

  //
  // Generating a grid or solving a puzzle cannot be interrupted, so code that
  // runs over the limit is left running in a daemon thread, which keeps a CPU
  // busy until the tool exits.
  //
  private def timed[A](code: => A): Option[(A, Double)] = {
    val result = new AtomicReference[Option[(A, Double)]](None)
    val thread = new Thread(() => {
      val start = System.nanoTime
      val value = code
      result.set(Some((value, (System.nanoTime - start) / 1e6)))
    })
    thread.setDaemon(true)
    thread.start()
    thread.join(limitMillis)
    result.get
  }

}
