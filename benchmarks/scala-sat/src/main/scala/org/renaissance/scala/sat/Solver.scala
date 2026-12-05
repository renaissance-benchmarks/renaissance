package org.renaissance.scala.sat

import cafesat.api.FormulaBuilder
import cafesat.api.FormulaBuilder.and
import cafesat.api.FormulaBuilder.or
import cafesat.api.Formulas.Formula
import cafesat.api.Solver.solveForSatisfiability

object Solver {

  /**
   * Solver takes a sudoku problem as a matrix of optional integers
   * and fills in the missing values to form a correct Sudoku grid.
   */
  def solve(puzzle: Array[Array[Option[Int]]]): Option[Array[Array[Int]]] = {

    val width = puzzle.length
    val widthBase = math.sqrt(width).toInt

    require(widthBase > 1 && (widthBase * widthBase) == width)
    require(puzzle.forall(row => row.length == width))

    val builder = new FormulaBuilder

    val sudoku = new Sudoku(widthBase)

    /**
     * Only the empty cells need a SAT variable. The value of a given cell
     * contributes nothing to search. Each empty cell only needs a variable
     * for the values it could still hold (instead of all `width` values).
     * This makes the encoding scale with the number of holes. For a puzzle
     * with a few holes with a single candidate each, solving becomes pure
     * elimination instead of a search over a `width`^3-variable encoding.
     */
    val holes: IndexedSeq[(Int, Int)] = sudoku.emptyCells(puzzle)

    val candidates: Map[(Int, Int), Set[Int]] =
      holes.map {
        case (row, col) => (row, col) -> sudoku.unusedIn(puzzle, sudoku.peersOf(row, col))
      }.toMap

    /**
     * `hasValue(row, col, k)` is true iff value `k+1` is placed in
     * hole `(row,col)`. Only defined where `k+1` is still a candidate
     * for that hole.
     */
    val hasValue = (
      for {
        (row, col) <- holes
        k <- candidates((row, col))
      } yield (row, col, k) -> builder.propVar()
    ).toMap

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
        val s = IndexedSeq.fill(n - 1)(builder.propVar())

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
     * There should be at least one value chosen for each hole.
     * Together with [[atMostOnePerCell]], this makes exactly one.
     */
    val atLeastOnePerCell =
      holes.map {
        case (row, col) =>
          or(candidates((row, col)).toIndexedSeq.map(k => hasValue((row, col, k))): _*)
      }

    /**
     * Each hole contains at most one value. Together with atLeastOnePerCell,
     * this makes exactly one.
     */
    val atMostOnePerCell =
      holes.flatMap {
        case (row, col) =>
          atMostOne(candidates((row, col)).toIndexedSeq.map(k => hasValue((row, col, k))))
      }

    /**
     * For each value, at most one hole in a given row/column/box may hold
     * it. Only holes whose candidate set still includes that value are
     * considered, because a hole that can no longer hold it has no variable for
     * it and is excluded without needing a clause to rule it out.
     */
    def uniqueInUnits(units: IndexedSeq[IndexedSeq[(Int, Int)]]): IndexedSeq[Formula] =
      units.flatMap { cells =>
        (1 to width).flatMap { k =>
          atMostOne(cells.collect {
            case (row, col) if candidates((row, col)).contains(k) => hasValue((row, col, k))
          })
        }
      }

    val isHole: Set[(Int, Int)] = holes.toSet

    def holesIn(units: IndexedSeq[IndexedSeq[(Int, Int)]]): IndexedSeq[IndexedSeq[(Int, Int)]] =
      units.map(_.filter(isHole))

    /**
     * There must be at most one of any value in each widthBase-by-widthBase box.
     *
     * This covers every pair of holes in the box, including same-row and
     * same-column pairs already implied by [[uniqueInRows]]/[[uniqueInColumns]].
     * The redundant clauses do not affect correctness but increase the clause
     * count slightly.
     */
    val uniqueInBox = uniqueInUnits(holesIn(sudoku.boxes))
    val uniqueInColumns = uniqueInUnits(holesIn(sudoku.columns))
    val uniqueInRows = uniqueInUnits(holesIn(sudoku.rows))

    /**
     * All constraints for a sudoku problem. Given cells need no clauses at
     * all, because their value is fixed by construction and not by the solver.
     */
    val allConstraints = atLeastOnePerCell ++ atMostOnePerCell ++ uniqueInColumns ++
      uniqueInRows ++ uniqueInBox

    /**
     * The whole grid should satisfy all constraints.
     */
    solveForSatisfiability(and(allConstraints: _*))
      .map { model =>
        sudoku.tabulate { (row, col) =>
          puzzle(row)(col).getOrElse(
            candidates((row, col)).find(k => model(hasValue((row, col, k)))).get
          )
        }
      }
  }

}
