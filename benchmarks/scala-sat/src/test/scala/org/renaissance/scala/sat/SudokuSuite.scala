package org.renaissance.scala.sat

import org.scalatest.funsuite.AnyFunSuite

class SudokuSuite extends AnyFunSuite {

  private val boxWidths = Seq(2, 3, 4, 5)

  private def forEachSudoku(check: Sudoku => Unit): Unit =
    boxWidths.foreach(boxWidth => check(new Sudoku(boxWidth)))

  test("boxWidth below 2 is rejected") {
    assertThrows[IllegalArgumentException](new Sudoku(1))
  }

  test("every kind of unit has width units with width cells each") {
    forEachSudoku { sudoku =>
      for (units <- Seq(sudoku.rows, sudoku.columns, sudoku.boxes)) {
        assert(units.size === sudoku.width)
        assert(units.forall(_.size == sudoku.width))
      }
    }
  }

  test("cells are all distinct cells of the grid in row-major order") {
    forEachSudoku { sudoku =>
      assert(sudoku.cells.size === sudoku.width * sudoku.width)
      assert(sudoku.cells.distinct === sudoku.cells)
      assert(sudoku.cells.sorted === sudoku.cells)
      assert(sudoku.cells.forall {
        case (row, col) =>
          row >= 0 && row < sudoku.width && col >= 0 && col < sudoku.width
      })
    }
  }

  test("units of each kind cover every cell exactly once") {
    forEachSudoku { sudoku =>
      for (units <- Seq(sudoku.rows, sudoku.columns, sudoku.boxes)) {
        assert(units.flatten.sorted === sudoku.cells)
      }
    }
  }

  test("cells of a row share the row and cells of a column share the column") {
    forEachSudoku { sudoku =>
      for (index <- 0 until sudoku.width) {
        assert(sudoku.rows(index).forall(_._1 == index))
        assert(sudoku.columns(index).forall(_._2 == index))
        assert(sudoku.rows(index) === sudoku.rowCells(index))
        assert(sudoku.columns(index) === sudoku.columnCells(index))
      }
    }
  }

  test("boxes are ordered by their position in the grid") {
    val sudoku = new Sudoku(2)
    assert(sudoku.boxes(0) === Seq((0, 0), (0, 1), (1, 0), (1, 1)))
    assert(sudoku.boxes(1) === Seq((0, 2), (0, 3), (1, 2), (1, 3)))
    assert(sudoku.boxes(2) === Seq((2, 0), (2, 1), (3, 0), (3, 1)))
    assert(sudoku.boxes(3) === Seq((2, 2), (2, 3), (3, 2), (3, 3)))
  }

  test("box of a cell is the box that contains the cell") {
    forEachSudoku { sudoku =>
      for ((row, col) <- sudoku.cells) {
        val box = sudoku.boxes.find(_.contains((row, col))).get
        assert(sudoku.boxCellsOf(row, col) === box)
      }
    }
  }

  test("box at the given coordinates starts at those coordinates") {
    forEachSudoku { sudoku =>
      for (start <- 0 until sudoku.width by sudoku.boxWidth) {
        assert(sudoku.boxCellsAt(start, start).head === ((start, start)))
      }
    }
  }
}
