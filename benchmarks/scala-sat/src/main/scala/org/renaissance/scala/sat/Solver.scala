package org.renaissance.scala.sat

import cafesat.api.FormulaBuilder.and
import cafesat.api.FormulaBuilder.or
import cafesat.api.FormulaBuilder.propVar
import cafesat.api.Formulas.Formula
import cafesat.api.Solver.solveForSatisfiability

object Solver {

  /**
   * Solver takes a sudoku problem as a matrix of optional integers
   * and fills in the missing values to form a correct Sudoku grid.
   */
  def solve(sudoku: Array[Array[Option[Int]]]): Option[Array[Array[Int]]] = {

    val width = sudoku.length
    val widthBase = math.sqrt(width).toInt

    require(widthBase > 1 && (widthBase * widthBase) == width)
    require(sudoku.forall(row => row.length == width))

    /**
     * `hasValue(r)(c)(k)` is true iff value `k+1` is placed in cell `(r,c)`.
     */
    val hasValue = sudoku.map(row => row.map(_ => Array.fill(width)(propVar())))

    /**
     * There should be at least one value chosen for each sudoku slot.
     * Together with [[atMostOnePerCell]], this makes exactly one.
     */
    val atLeastOnePerCell =
      hasValue.flatMap(row => row.map(values => or(values.toIndexedSeq: _*)))

    /**
     * Encodes "at most one of `literals` is true" using the sequential
     * encoding (Sinz 2005), which uses O(n) auxiliary variables and O(n)
     * clauses, compared to O(n^2) clauses of the pairwise encoding.
     *
     * A balanced binary tree encoding with the same O(n) clauses/variables,
     * but O(log n) implication depth (instead of O(n)) has no effect. The
     * solver in CaFeSAT uses a watched-literal scheme where propagation
     * cost corresponds to clauses touched, not chain length.
     */
    def atMostOne(literals: IndexedSeq[Formula]): IndexedSeq[Formula] = {
      val n = literals.length
      if (n <= 1) {
        IndexedSeq.empty
      } else {
        // s(i) stands for "at least one of literals(0..i) is true".
        val s = IndexedSeq.fill(n - 1)(propVar())

        val clauses = IndexedSeq.newBuilder[Formula]
        clauses += (!literals(0) || s(0))

        for (i <- 1 until n - 1) {
          clauses += (!literals(i) || s(i))
          clauses += (!s(i - 1) || s(i))
          clauses += (!literals(i) || !s(i - 1))
        }

        clauses += (!literals(n - 1) || !s(n - 2))
        clauses.result()
      }
    }

    /**
     * There must be at most one of any value in each widthBase×widthBase box.
     * Here, `k` is the value, `i` and `j` are the box coordinates, and `r`
     * and `c` are the row/column coordinates within the box.
     *
     * This covers every pair of cells in the box, including same-row and
     * same-column pairs already implied by [[uniqueInRows]]/[[uniqueInColumns]].
     * The redundant clauses do not affect correctness, just increases clause
     * count a bit.
     *
     * The pairwise encoding skipped those clauses, but [[atMostOne]] takes a
     * flat set of literals, not a curated set of pairs, so there is no clean
     * way to exclude them here.
     */
    val uniqueInBox = (
      for {
        k <- 0 until width
        i <- 0 until widthBase
        j <- 0 until widthBase
      } yield atMostOne(
        for {
          r <- 0 until widthBase
          c <- 0 until widthBase
        } yield hasValue(widthBase * i + r)(widthBase * j + c)(k)
      )
    ).flatten

    /**
     * In each column, each value appears at most once.
     */
    val uniqueInColumns = (
      for {
        c <- 0 until width
        k <- 0 until width
      } yield atMostOne((0 until width).map(r => hasValue(r)(c)(k)))
    ).flatten

    /**
     * In each row, each value appears at most once.
     */
    val uniqueInRows = (
      for {
        r <- 0 until width
        k <- 0 until width
      } yield atMostOne((0 until width).map(c => hasValue(r)(c)(k)))
    ).flatten

    /**
     * Each cell contains at most one value. Together with atLeastOnePerCell,
     * this makes exactly one.
     */
    val atMostOnePerCell = (
      for {
        r <- 0 until width
        c <- 0 until width
      } yield atMostOne(hasValue(r)(c).toIndexedSeq)
    ).flatten

    /**
     * Each pre-filled cell is fixed to its given value.
     */
    val givenValues =
      for {
        r <- 0 until width;
        c <- 0 until width
        if sudoku(r)(c).isDefined
      } yield or(hasValue(r)(c)(sudoku(r)(c).get - 1))

    /**
     * All constraints for a sudoku problem.
     */
    val allConstraints = atLeastOnePerCell ++ atMostOnePerCell ++ uniqueInColumns ++
      uniqueInRows ++ uniqueInBox ++ givenValues

    /**
     * The whole grid should satisfy all constraints.
     */
    solveForSatisfiability(and(allConstraints.toIndexedSeq: _*))
      .map(model =>
        hasValue.map(row => row.map(values => values.indexWhere(v => model(v)) + 1))
      )
  }

}
