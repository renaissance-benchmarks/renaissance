package org.renaissance.scala.sat

import org.scalatest.funsuite.AnyFunSuite

class GeneratorSuite extends AnyFunSuite {

  private def cellsOf(puzzle: Array[Array[Option[Int]]]): Seq[Seq[Option[Int]]] =
    puzzle.map(_.toSeq).toSeq

  private def holesOf(puzzle: Array[Array[Option[Int]]]): Set[(Int, Int)] =
    (for {
      (row, rowIndex) <- puzzle.zipWithIndex
      (cell, colIndex) <- row.zipWithIndex
      if cell.isEmpty
    } yield (rowIndex, colIndex)).toSet

  test("puzzle from the same width, hole count and seed is the same") {
    assert(cellsOf(Generator.puzzle(4, 120, 18)) === cellsOf(Generator.puzzle(4, 120, 18)))
  }

  test("puzzle with more holes from the same seed differs only by the additional holes") {
    val fewer = Generator.puzzle(4, 100, 18)
    val more = Generator.puzzle(4, 150, 18)

    assert(holesOf(fewer).subsetOf(holesOf(more)))
    for ((row, col) <- new Sudoku(4).cells if more(row)(col).isDefined)
      assert(more(row)(col) === fewer(row)(col), s"cell ($row, $col)")
  }

  test("puzzle has the given number of holes") {
    assert(holesOf(Generator.puzzle(3, 40, 18)).size === 40)
  }

  test("puzzle without holes is a solved grid") {
    val sudoku = new Sudoku(4)
    val grid = Generator.puzzle(4, 0, 18)

    for (unit <- sudoku.rows ++ sudoku.columns ++ sudoku.boxes) {
      val values = unit.map { case (row, col) => grid(row)(col).get }
      assert(values.sorted === (1 to sudoku.width), s"unit: $unit")
    }
  }

}
