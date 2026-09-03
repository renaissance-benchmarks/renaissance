package org.renaissance.scala.sat

import cafesat.api.FormulaBuilder.and
import cafesat.api.FormulaBuilder.or
import cafesat.api.FormulaBuilder.propVar
import cafesat.api.Solver.solveForSatisfiability

object Solver {

  /**
   * Solver takes a sudoku problem as a matrix of optional integers
   * and fills in the missing values to form a correct Sudoku grid.
   */
  def solve(sudoku: Array[Array[Option[Int]]]): Option[Array[Array[Int]]] = {

    /**
     * Each slot on the Sudoku board has `width` associated variables (V0..V_{width-1}),
     * each variable Vi denoting whether the value (i+1) was chosen for the
     * respective slot.
     */
    val width = sudoku.length
    val widthBase = math.sqrt(width).toInt

    require(widthBase > 1 && (widthBase * widthBase) == width)
    require(sudoku.forall(row => row.length == width))

    val vars = sudoku.map(row => row.map(_ => Array.fill(width)(propVar())))

    /**
     * There should be at least one value chosen for each sudoku slot.
     */
    val onePerEntry = vars.flatMap(row => row.map(vs => or(vs.toIndexedSeq: _*)))

    /**
     * There must be at most one of any value in each widthBase×widthBase box.
     * Here, `k` is the value, `i` and `j` are the box coordinates, and
     * `r1`/`r2` are distinct rows within the box (r2 > r1), with `c1`/`c2`
     * ranging over all column combinations within the box.
     * Same-row pairs within a box are already covered by uniqueInRows.
     */
    val uniqueInGrid = for {
      k <- 0 to width - 1
      i <- 0 to widthBase - 1
      j <- 0 to widthBase - 1
      r1 <- 0 to widthBase - 1
      c1 <- 0 to widthBase - 1
      c2 <- 0 to widthBase - 1
      r2 <- r1 + 1 to widthBase - 1
      if c1 != c2
    } yield !vars(widthBase * i + r1)(widthBase * j + c1)(k) ||
      !vars(widthBase * i + r2)(widthBase * j + c2)(k)

    /**
     * In each column, each value appears at most once.
     */
    val uniqueInColumns = for {
      c <- 0 to width - 1
      k <- 0 to width - 1
      r1 <- 0 to width - 2;
      r2 <- r1 + 1 to width - 1
    } yield !vars(r1)(c)(k) || !vars(r2)(c)(k)

    /**
     * In each row, each value appears at most once.
     */
    val uniqueInRows = for {
      r <- 0 to width - 1
      k <- 0 to width - 1
      c1 <- 0 to width - 2;
      c2 <- c1 + 1 to width - 1
    } yield !vars(r)(c1)(k) || !vars(r)(c2)(k)

    /**
     * Each cell contains at most one value.
     */
    val atMostOnePerCell = for {
      r <- 0 to width - 1
      c <- 0 to width - 1
      k1 <- 0 to width - 2;
      k2 <- k1 + 1 to width - 1
    } yield !vars(r)(c)(k1) || !vars(r)(c)(k2)

    /**
     * Fix each pre-filled cell to its given value.
     */
    val forcedEntries = for {
      r <- 0 to width - 1
      c <- 0 to width - 1
      if sudoku(r)(c).isDefined
    } yield or(vars(r)(c)(sudoku(r)(c).get - 1))

    /**
     * All constraints for a sudoku problem.
     */
    val allConstraints = onePerEntry ++ atMostOnePerCell ++ uniqueInColumns ++ uniqueInRows ++
      uniqueInGrid ++ forcedEntries

    /**
     * The whole grid should satisfy all constraints.
     */
    solveForSatisfiability(and(allConstraints.toIndexedSeq: _*))
      .map(model => vars.map(row => row.map(vs => vs.indexWhere(v => model(v)) + 1)))
  }

}
