package org.renaissance.scala.sat

/**
 * The structure of a Sudoku grid with boxes of widthBase x widthBase cells,
 * described by cell coordinates. A cell is a (row, col) pair.
 */
final class Sudoku(val widthBase: Int) {
  require(widthBase > 1, "widthBase must be greater than 1")

  val width: Int = widthBase * widthBase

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
}
