package org.renaissance.scala.sat

import scala.reflect.ClassTag

/**
 * The structure of a Sudoku grid with boxes of widthBase x widthBase cells,
 * described by cell coordinates. A cell is a (row, col) pair.
 */
final class Sudoku(val widthBase: Int) {
  require(widthBase > 1, "widthBase must be greater than 1")

  val width: Int = widthBase * widthBase

  val cellCount: Int = width * width

  /*
   * All cells of the grid in row-major order.
   */
  val cells: IndexedSeq[(Int, Int)] =
    for {
      row <- 0 until width
      col <- 0 until width
    } yield (row, col)

  /*
   * The cells of every row, every column and every box in row-major order.
   * Boxes are ordered by the position of the box in the grid, so the box
   * with index i has the box row i / widthBase and the box column i % widthBase.
   */
  val rows: IndexedSeq[IndexedSeq[(Int, Int)]] =
    (0 until width).map(rowCells)

  val columns: IndexedSeq[IndexedSeq[(Int, Int)]] =
    (0 until width).map(columnCells)

  val boxes: IndexedSeq[IndexedSeq[(Int, Int)]] =
    for {
      boxRow <- 0 until widthBase
      boxCol <- 0 until widthBase
    } yield boxCellsAt(boxRow * widthBase, boxCol * widthBase)

  /*
   * The boxes on the diagonal of the grid. They do not share any row or column.
   */
  val diagonalBoxes: IndexedSeq[IndexedSeq[(Int, Int)]] =
    (0 until widthBase).map(index => boxes(index * (widthBase + 1)))

  def rowCells(row: Int): IndexedSeq[(Int, Int)] =
    (0 until width).map((row, _))

  def columnCells(col: Int): IndexedSeq[(Int, Int)] =
    (0 until width).map((_, col))

  /**
   * Returns the cells of the box whose top left cell is at the given coordinates.
   */
  def boxCellsAt(startRow: Int, startCol: Int): IndexedSeq[(Int, Int)] =
    for {
      row <- startRow until startRow + widthBase
      col <- startCol until startCol + widthBase
    } yield (row, col)

  /**
   * Returns the cells of the box that contains the given cell.
   */
  def boxCellsOf(row: Int, col: Int): IndexedSeq[(Int, Int)] =
    boxCellsAt((row / widthBase) * widthBase, (col / widthBase) * widthBase)

  /**
   * Returns the cells that share a row, column or box with the given cell,
   * excluding the cell itself.
   */
  def peersOf(row: Int, col: Int): IndexedSeq[(Int, Int)] =
    (rowCells(row) ++ columnCells(col) ++ boxCellsOf(row, col)).distinct.filter(_ != (row, col))

  /*
   * peers(row)(col) lists the cells sharing a row, column, or box
   * with (row, col), excluding (row, col) itself.
   */
  lazy val peers: Array[Array[IndexedSeq[(Int, Int)]]] =
    tabulate(peersOf(_, _))

  /**
   * Returns a grid with the value computed by `valueAt` for each cell.
   */
  def tabulate[T: ClassTag](valueAt: (Int, Int) => T): Array[Array[T]] =
    Array.tabulate(width, width)(valueAt)

  /**
   * Returns the cells without a value in the grid in row-major order.
   */
  def emptyCells(grid: Array[Array[Option[Int]]]): IndexedSeq[(Int, Int)] =
    cells.filter { case (row, col) => grid(row)(col).isEmpty }

  /**
   * Returns the values that do not occur in any of the given cells.
   */
  def unusedIn(grid: Array[Array[Option[Int]]], cells: Iterable[(Int, Int)]): Set[Int] =
    (1 to width).toSet -- cells.flatMap { case (row, col) => grid(row)(col) }
}
