package org.renaissance.scala.sat

import org.scalatest.funsuite.AnyFunSuite

class SudokuSuite extends AnyFunSuite {

  private val widthBases = Seq(2, 3, 4, 5)

  private def forEachSudoku(check: Sudoku => Unit): Unit =
    widthBases.foreach(widthBase => check(new Sudoku(widthBase)))

  test("widthBase below 2 is rejected") {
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

  test("cell count is the number of cells in the grid") {
    forEachSudoku { sudoku =>
      assert(sudoku.cellCount === sudoku.cells.size)
    }
  }

  test("cells are all distinct cells of the grid in row-major order") {
    forEachSudoku { sudoku =>
      assert(sudoku.cells.size === sudoku.cellCount)
      assert(sudoku.cells.distinct === sudoku.cells)
      assert(sudoku.cells.sorted === sudoku.cells)
      assert(sudoku.cells.forall { case (row, col) =>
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

  test("diagonal boxes are the boxes starting on the diagonal of the grid") {
    forEachSudoku { sudoku =>
      val diagonalStarts = (0 until sudoku.width by sudoku.widthBase).map(start => (start, start))

      assert(sudoku.diagonalBoxes.map(_.head) === diagonalStarts)
      assert(sudoku.diagonalBoxes.forall(sudoku.boxes.contains))
    }
  }

  test("diagonal boxes do not share rows or columns") {
    forEachSudoku { sudoku =>
      val cells = sudoku.diagonalBoxes.flatten

      assert(cells.map(_._1).distinct.size === cells.size / sudoku.widthBase)
      assert(cells.map(_._2).distinct.size === cells.size / sudoku.widthBase)
    }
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
      for (start <- 0 until sudoku.width by sudoku.widthBase) {
        assert(sudoku.boxCellsAt(start, start).head === ((start, start)))
      }
    }
  }

  test("peers are the other cells of the row, column and box of the cell") {
    forEachSudoku { sudoku =>
      for ((row, col) <- sudoku.cells) {
        val expected =
          (sudoku.rows(row) ++ sudoku.columns(col) ++ sudoku.boxCellsOf(row, col))
            .toSet - ((row, col))

        val peers = sudoku.peersOf(row, col)
        assert(peers.toSet === expected)
        assert(peers.distinct.size === peers.size)
      }
    }
  }

  test("table of peers has the peers of every cell") {
    forEachSudoku { sudoku =>
      for ((row, col) <- sudoku.cells) {
        assert(sudoku.peers(row)(col) === sudoku.peersOf(row, col))
      }
    }
  }

  test("peers of a cell number 2 * (width - 1) + (widthBase - 1)^2") {
    forEachSudoku { sudoku =>
      val expected = 2 * (sudoku.width - 1) + (sudoku.widthBase - 1) * (sudoku.widthBase - 1)
      for ((row, col) <- sudoku.cells) {
        assert(sudoku.peersOf(row, col).size === expected)
      }
    }
  }

  test("peers are symmetric") {
    forEachSudoku { sudoku =>
      for ((row, col) <- sudoku.cells; (peerRow, peerCol) <- sudoku.peersOf(row, col)) {
        assert(sudoku.peersOf(peerRow, peerCol).contains((row, col)))
      }
    }
  }

  test("tabulate creates a grid with the computed value in each cell") {
    forEachSudoku { sudoku =>
      val grid = sudoku.tabulate((row, col) => 100 * row + col)

      assert(grid.length === sudoku.width)
      assert(grid.forall(_.length == sudoku.width))
      assert(sudoku.cells.forall { case (row, col) => grid(row)(col) == 100 * row + col })
    }
  }

  test("empty cells are the cells without a value in row-major order") {
    val sudoku = new Sudoku(2)
    val grid = Array.fill[Option[Int]](4, 4)(Some(1))
    grid(0)(3) = None
    grid(2)(1) = None

    assert(sudoku.emptyCells(grid) === Seq((0, 3), (2, 1)))
  }

  test("values unused in the cells are the values missing from them") {
    val sudoku = new Sudoku(2)
    val grid = Array.fill[Option[Int]](4, 4)(None)
    grid(0)(0) = Some(1)
    grid(0)(1) = Some(3)
    grid(1)(0) = Some(3)

    assert(sudoku.unusedIn(grid, sudoku.boxCellsAt(0, 0)) === Set(2, 4))
    assert(sudoku.unusedIn(grid, sudoku.rowCells(3)) === Set(1, 2, 3, 4))
  }
}
