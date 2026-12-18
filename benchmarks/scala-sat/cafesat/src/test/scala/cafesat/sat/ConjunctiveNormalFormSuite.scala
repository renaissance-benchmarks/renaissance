package cafesat
package sat

import asts.core.Trees._
import asts.fol.Trees._
import Solver.Results._

import org.scalatest.funsuite.AnyFunSuite

class ConjunctiveNormalFormSuite extends AnyFunSuite {

  private implicit val emptyContext: Context = Context(util.SilentLogger)

  private val a = PropositionalVariable("a")
  private val b = PropositionalVariable("b")
  private val c = PropositionalVariable("c")
  private val vars = List("a", "b", "c")

  private def eval(f: Formula, assignment: Map[String, Boolean]): Boolean = f match {
    case PropositionalVariable(name) => assignment(name)
    case Not(g) => !eval(g, assignment)
    case And(gs) => gs.forall(eval(_, assignment))
    case Or(gs) => gs.exists(eval(_, assignment))
    case Implies(g, h) => !eval(g, assignment) || eval(h, assignment)
    case Iff(g, h) => eval(g, assignment) == eval(h, assignment)
    case _ => sys.error(s"unsupported formula: $f")
  }

  private def assignments: Seq[Map[String, Boolean]] =
    (0 until (1 << vars.size)).map(assignmentFromBits(_))

  // The i-th variable is true if bit i of the argument is set.
  private def assignmentFromBits(bits: Int): Map[String, Boolean] =
    vars.zipWithIndex.map { case (v, i) => v -> isBitSet(bits, i) }.toMap

  private def isBitSet(bits: Int, index: Int): Boolean =
    (bits >> index & 1) == 1

  private def isSatByTruthTable(f: Formula): Boolean =
    assignments.exists(eval(f, _))

  private def solve(f: Formula): (Set[Set[Literal]], Int, Map[Formula, Int], Result) = {
    val (cnf, nbVars, varToId) = ConjunctiveNormalForm(f)
    val solver = new Solver(nbVars)
    cnf.foreach(solver.addClause)
    (cnf, nbVars, varToId, solver.solve())
  }

  //
  // Formulas with and without repeated compound subformulas. The list needs
  // to contain both satisfiable and unsatisfiable formulas. With only
  // satisfiable ones, the comparison with the truth table could not detect a
  // conversion that drops constraints.
  //
  private val formulas: List[Formula] = List(
    Or(And(a, b, c), And(a, b)),
    And(Or(a, b, c), Or(a, Not(b)), Or(b, Not(c))),
    And(Or(Not(a), c), Or(a, Not(b)), Or(b, Not(c)), Or(c, b), Or(Not(a), Not(b))),
    Implies(Or(Not(a), c), Or(a, Not(b))),
    Iff(Or(Not(a), c), And(a, Not(b))),
    Iff(a, b),

    // repeated compound subformulas
    And(Or(a, b), Or(a, b), Or(a, b)),
    And(Or(a, b), Not(Or(a, b))),
    And(Iff(a, b), Iff(a, b), Implies(Iff(a, b), c)),
    Or(And(Not(a), Not(b)), And(Not(a), Not(b)), And(Not(a), c)),
    Iff(And(a, Not(b)), Not(Implies(a, b))),
    Not(Iff(Or(a, b), Or(a, b)))
  )

  test("cnf is equisatisfiable with the formula") {
    for (f <- formulas) {
      val (_, _, _, result) = solve(f)
      assert(result.isInstanceOf[Satisfiable] === isSatByTruthTable(f), s"formula: $f")
    }
  }

  test("model of the cnf satisfies the formula") {
    for (f <- formulas) {
      val (cnf, _, varToId, result) = solve(f)
      result match {
        case Satisfiable(model) =>
          assert(Eval(cnf, model), s"formula: $f")
          val modelAssignment = varToId.collect { case (PropositionalVariable(name), id) => name -> model(id) }

          // Variables absent from the formula are irrelevant, so default them.
          assert(eval(f, vars.map(_ -> false).toMap ++ modelAssignment), s"formula: $f")
        case _ => ()
      }
    }
  }

  test("repeated subformulas are not constrained independently") {
    val shared = Or(a, b)
    val (_, _, _, result) = solve(And(shared, Not(shared)))
    assert(result === Unsatisfiable)
  }

  private def literalsOf(varToId: Map[Formula, Int], literals: Formula*): Set[Literal] =
    literals.map {
      case Not(v) => new Literal(varToId(v), false)
      case v => new Literal(varToId(v), true)
    }.toSet

  test("conjunction of clauses is converted to the same clauses without new variables") {
    val (cnf, nbVars, varToId) = ConjunctiveNormalForm(And(Or(a, b, c), Or(a, Not(b)), Or(Not(b), Not(c)), c))
    assert(nbVars === 3)
    assert(cnf === Set(
      literalsOf(varToId, a, b, c), literalsOf(varToId, a, Not(b)), literalsOf(varToId, Not(b), Not(c)), literalsOf(varToId, c)
    ))
  }

  test("implications and negated conjunctions of literals are converted to clauses without new variables") {
    val (cnf, nbVars, varToId) = ConjunctiveNormalForm(And(Implies(a, Not(b)), Not(And(b, c)), Not(Or(a, Not(c)))))
    assert(nbVars === 3)
    assert(cnf === Set(
      literalsOf(varToId, Not(a), Not(b)), literalsOf(varToId, Not(b), Not(c)), literalsOf(varToId, Not(a)), literalsOf(varToId, c)
    ))
  }

  test("negation of a subformula does not add a variable") {
    val (_, nbVarsPlain, _) = ConjunctiveNormalForm(Or(And(a, b), c))
    val (_, nbVarsNegated, _) = ConjunctiveNormalForm(Or(Not(And(a, b)), Not(c)))
    assert(nbVarsNegated === nbVarsPlain)
  }

  test("compound subformula of a clause gets one variable however often it occurs") {
    val (_, nbVars1, _) = ConjunctiveNormalForm(Or(And(a, b), c))
    val (_, nbVars3, _) = ConjunctiveNormalForm(And(Or(And(a, b), c), Or(And(a, b), Not(c)), Or(Not(And(a, b)), c)))
    assert(nbVars3 === nbVars1)
  }

  test("converting a formula twice produces the same clauses in the same order") {
    for (f <- formulas) {
      val (cnf1, _, _) = ConjunctiveNormalForm(f)
      val (cnf2, _, _) = ConjunctiveNormalForm(f)
      assert(cnf1.toList.map(_.toList) === cnf2.toList.map(_.toList), s"formula: $f")
    }
  }

}
