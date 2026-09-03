package org.renaissance.scala.sat

class Generator(val boxWidth: Int) {
  require(boxWidth > 1, "boxWidth must be greater than 1")

  val width: Int = boxWidth * boxWidth

  private val sudoku = new Sudoku(boxWidth)

  private def unusedInBox(r: Int, c: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    val boxR = r / boxWidth * boxWidth
    val boxC = c / boxWidth * boxWidth

    var output = (1 to width).toSet
    for (r <- boxR until boxR + boxWidth; c <- boxC until boxC + boxWidth) {
      output -= sudoku(r)(c).getOrElse(0)
    }

    output
  }

  private def unusedInRow(r: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    var output = (1 to width).toSet
    for (c <- 0 until width) {
      output -= sudoku(r)(c).getOrElse(0)
    }

    output
  }

  private def unusedInCol(c: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    var output = (1 to width).toSet
    for (r <- 0 until width) {
      output -= sudoku(r)(c).getOrElse(0)
    }

    output
  }

  /*
   * Generator of sudoku
   */
  def generate(seed: Int): Array[Array[Int]] = {
    val sudoku = Array.fill[Option[Int]](width, width)(None)
    val rng = new scala.util.Random(seed)

    // Generate the boxWidth diagonal blocks with a random permutation each
    for (b <- 0 until width by boxWidth) {
      val nums = rng.shuffle((1 to width).toList)
      var idx = 0
      for (r <- b until b + boxWidth; c <- b until b + boxWidth) {
        sudoku(r)(c) = Some(nums(idx))
        idx += 1
      }
    }

    // Fill remaining cells using backtracking
    def fill(cells: List[(Int, Int)]): Boolean =
      cells match {
        case Nil => true
        case (r, c) :: rest =>
          val candidates = rng.shuffle(
            (unusedInBox(r, c, sudoku) & unusedInRow(r, sudoku) & unusedInCol(c, sudoku)).toList
          )
          candidates.exists { v =>
            sudoku(r)(c) = Some(v)
            if (fill(rest)) true
            else { sudoku(r)(c) = None; false }
          }
      }

    val emptyCells = (
      for {
        r <- 0 until width
        c <- 0 until width
        if sudoku(r)(c).isEmpty
      } yield (r, c)
    ).toList

    if (!fill(emptyCells)) {
      return generate(seed + 1)
    }

    sudoku.map(_.map(_.get))
  }

  /*
   * Returns a copy of the solved grid with holeCount cells cleared, spread
   * evenly across the boxes.
   */
  def punchHoles(
    filledGrid: Array[Array[Int]],
    holeCount: Int,
    seed: Int
  ): Array[Array[Option[Int]]] = {
    require(
      holeCount >= 0 && holeCount <= sudoku.cellCount,
      s"holeCount must be between 0 and ${sudoku.cellCount}, was $holeCount"
    )

    val rng = new scala.util.Random(seed)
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
