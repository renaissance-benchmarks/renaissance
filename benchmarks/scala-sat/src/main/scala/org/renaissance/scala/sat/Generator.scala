package org.renaissance.scala.sat

class Generator(val widthBase: Int) {
  require(widthBase > 1, "widthBase must be greater than 1")

  val width: Int = widthBase * widthBase

  private def unusedInBox(r: Int, c: Int, sudoku: Array[Array[Option[Int]]]): Set[Int] = {
    val boxR = r / widthBase * widthBase
    val boxC = c / widthBase * widthBase

    var output = (1 to width).toSet
    for (r <- boxR until boxR + widthBase; c <- boxC until boxC + widthBase) {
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

    // Generate the widthBase diagonal blocks with a random permutation each
    for (b <- 0 until width by widthBase) {
      val nums = rng.shuffle((1 to width).toList)
      var idx = 0
      for (r <- b until b + widthBase; c <- b until b + widthBase) {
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

  def punchHoles(
    filledGrid: Array[Array[Int]],
    holeCount: Int,
    seed: Int
  ): Array[Array[Option[Int]]] = {
    require(
      holeCount >= 0 && holeCount <= width,
      s"holeCount must be between 0 and $width (one hole per box), was $holeCount"
    )

    val rng = new scala.util.Random(seed)
    val puzzle = filledGrid.map(_.map(v => Some(v): Option[Int]))

    // Punching more than one hole per box can create an "unavoidable set"
    // (e.g. a 2x2 rectangle spanning two boxes) that admits more than one
    // solution, so at most one clue is removed from each box.
    val punchedBoxes = scala.collection.mutable.Set[Int]()
    var remainingHoles = holeCount
    while (remainingHoles > 0) {
      val r = rng.nextInt(this.width)
      val c = rng.nextInt(this.width)
      val box = (r / widthBase) * widthBase + (c / widthBase)
      if (puzzle(r)(c).isDefined && !punchedBoxes.contains(box)) {
        puzzle(r)(c) = None
        punchedBoxes += box
        remainingHoles -= 1
      }
    }
    puzzle
  }
}
