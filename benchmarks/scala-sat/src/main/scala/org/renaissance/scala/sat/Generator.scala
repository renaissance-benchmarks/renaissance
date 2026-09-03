package org.renaissance.scala.sat

final class Generator(val widthBase: Int) {
  private val sudoku = new Sudoku(widthBase)

  /*
   * Generator of sudoku. Takes the random source from the caller instead of
   * a seed, so that the caller decides how the state of `rng` is shared or
   * split across calls.
   */
  def generate(rng: scala.util.Random): Array[Array[Int]] =
    //
    // A failed attempt consumes draws from the RNG, so retrying with the
    // same RNG produces a different attempt without a new seed.
    //
    LazyList.continually(attempt(rng)).flatten.head

  private def attempt(rng: scala.util.Random): Option[Array[Array[Int]]] = {
    val grid = seedDiagonalBoxes(rng)
    if (fill(grid, sudoku.emptyCells(grid).toSet, rng)) Some(grid.map(_.map(_.get))) else None
  }

  /*
   * Returns a grid with a random permutation of the values in each of the
   * diagonal boxes. The boxes do not share rows or columns, so any such
   * choice is consistent, and the search only has to fill in the rest.
   */
  private def seedDiagonalBoxes(rng: scala.util.Random): Array[Array[Option[Int]]] = {
    val seeded: Map[(Int, Int), Int] =
      sudoku.diagonalBoxes.flatMap(box => rng.shuffle(box).zip(1 to sudoku.width)).toMap

    sudoku.tabulate((row, col) => seeded.get((row, col)))
  }

  private def candidatesAt(grid: Array[Array[Option[Int]]], row: Int, col: Int): Set[Int] =
    sudoku.unusedIn(grid, sudoku.peersOf(row, col))

  /*
   * Fills the remaining cells using backtracking and always picks the cell
   * with the fewest candidates (minimum remaining values, MRV) instead of
   * using a fixed cell order. This reaches a dead end in a tightly
   * constrained cell sooner, instead of spending a long time filling
   * loosely constrained cells first and backtracking a lot. For widthBase=5
   * (25x25) it reduces the time from 14.7 s to 6.3 s compared to a fixed
   * cell order, but widthBase=6 (36x36) still takes about 230 s. Fixing
   * that would need forward checking, which notices right away when a
   * placement empties the candidates of another cell, and that in turn
   * needs incremental per-cell candidate tracking with proper undo.
   */
  private def fill(
    grid: Array[Array[Option[Int]]],
    remaining: Set[(Int, Int)],
    rng: scala.util.Random
  ): Boolean =
    if (remaining.isEmpty) {
      true
    } else {
      val (row, col) = remaining.minBy { case (r, c) => candidatesAt(grid, r, c).size }
      val candidates = rng.shuffle(candidatesAt(grid, row, col).toList)
      candidates.exists { value =>
        grid(row)(col) = Some(value)
        if (fill(grid, remaining - ((row, col)), rng)) true
        else { grid(row)(col) = None; false }
      }
    }

  /**
   * Returns a copy of the solved grid with holeCount cells cleared, spread
   * evenly across the boxes. The random source is supplied by the caller so
   * that puzzles punched from the same grid can use independent sources.
   */
  def punchHoles(
    filledGrid: Array[Array[Int]],
    holeCount: Int,
    rng: scala.util.Random
  ): Array[Array[Option[Int]]] = {
    require(
      holeCount >= 0 && holeCount <= sudoku.cellCount,
      s"holeCount must be between 0 and ${sudoku.cellCount}, was $holeCount"
    )

    val boxCellOrder = sudoku.boxes.map(rng.shuffle(_))
    val holes = holeCoordinates(boxCellOrder, holeCount)
    withHoles(filledGrid, holes)
  }

  /*
   * Selects holeCount coordinates in rounds instead of completely at random,
   * which keeps clue density roughly even across the grid. Round 0 takes the
   * first cell of every box, round 1 the second cell of every box, and so on.
   */
  private def holeCoordinates(
    boxCellOrder: IndexedSeq[IndexedSeq[(Int, Int)]],
    holeCount: Int
  ): Set[(Int, Int)] =
    boxCellOrder.transpose.flatten.take(holeCount).toSet

  /*
   * Returns a copy of the grid with None at the given coordinates.
   */
  private def withHoles(
    grid: Array[Array[Int]],
    holes: Set[(Int, Int)]
  ): Array[Array[Option[Int]]] =
    sudoku.tabulate { (row, col) =>
      if (holes((row, col))) None else Some(grid(row)(col))
    }
}
