package org.renaissance.scala.sat

import scala.collection.mutable

final class Generator(val widthBase: Int) {
  private val sudoku = new Sudoku(widthBase)

  private val peers = sudoku.peers

  /**
   * Generates a Sudoku puzzle using the given RNG.
   */
  def generate(rng: scala.util.Random): Array[Array[Int]] =
    //
    // A failed attempt consumes draws from the RNG, so retrying with the
    // same RNG produces a different attempt without a new seed.
    //
    LazyList.continually(attempt(rng)).flatten.head

  private def attempt(rng: scala.util.Random): Option[Array[Array[Int]]] = {
    val grid = seedDiagonalBoxes(rng)
    val board = new Board(grid)
    if (fill(board, sudoku.emptyCells(grid).toSet, rng)) Some(board.solved) else None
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

  /*
   * Returns the candidates of the cell, which are the values not present in
   * any peer. A filled cell has none.
   */
  private def candidatesAt(grid: Array[Array[Option[Int]]], row: Int, col: Int): Set[Int] =
    if (grid(row)(col).isDefined) Set.empty else sudoku.unusedIn(grid, peers(row)(col))

  /*
   * The grid and the candidates of its cells representing the mutable state
   * of the search. The candidates are maintained incrementally while cells
   * are filled and backtracked. This makes picking the cell with the fewest
   * candidates and detecting a dead end as soon as it is created (forward
   * checking) cheap.
   */
  private final class Board(grid: Array[Array[Option[Int]]]) {

    private val candidates: Array[Array[mutable.Set[Int]]] =
      sudoku.tabulate((row, col) => mutable.Set.from(candidatesAt(grid, row, col)))

    def candidatesOf(cell: (Int, Int)): List[Int] =
      candidates(cell._1)(cell._2).toList

    def mrvCell(remaining: Set[(Int, Int)]): (Int, Int) =
      remaining.minBy { case (row, col) => candidates(row)(col).size }

    /*
     * Places a `value` at the cell and removes it from the candidates of every
     * (empty) peer. Returns the peers that lost `value` as a result, so the
     * caller can undo it on backtrack.
     */
    def place(cell: (Int, Int), value: Int): IndexedSeq[(Int, Int)] = {
      val (row, col) = cell

      grid(row)(col) = Some(value)

      val affected = peers(row)(col).filter {
        case (peerRow, peerCol) =>
          grid(peerRow)(peerCol).isEmpty && candidates(peerRow)(peerCol).contains(value)
      }

      for ((peerRow, peerCol) <- affected) {
        candidates(peerRow)(peerCol) -= value
      }

      affected
    }

    /*
     * Undoes `value` placement by adding it back to every affected peer.
     * A peer is affected only if the placement removed `value` from its
     * candidates. Because placements are undone in reverse order, every
     * peer gets back exactly what it lost.
     */
    def unplace(cell: (Int, Int), value: Int, affected: IndexedSeq[(Int, Int)]): Unit = {
      val (row, col) = cell

      grid(row)(col) = None

      for ((peerRow, peerCol) <- affected) {
        candidates(peerRow)(peerCol) += value
      }
    }

    def hasDeadEnd(affected: IndexedSeq[(Int, Int)]): Boolean =
      affected.exists { case (row, col) => candidates(row)(col).isEmpty }

    def solved: Array[Array[Int]] =
      grid.map(_.map(_.get))
  }

  /*
   * Fills the remaining cells using backtracking that always continues
   * with the cell that has the fewest candidates (minimum remaining
   * values, MRV) and uses forward checking for aggressive pruning of
   * dead ends.
   */
  private def fill(board: Board, remaining: Set[(Int, Int)], rng: scala.util.Random): Boolean =
    if (remaining.isEmpty) {
      true
    } else {
      val cell = board.mrvCell(remaining)
      rng.shuffle(board.candidatesOf(cell)).exists { value =>
        val affected = board.place(cell, value)
        val success = !board.hasDeadEnd(affected) && fill(board, remaining - cell, rng)
        if (!success) board.unplace(cell, value, affected)
        success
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
