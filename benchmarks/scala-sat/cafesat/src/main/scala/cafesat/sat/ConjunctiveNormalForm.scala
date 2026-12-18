package cafesat
package sat

import asts.core.Trees._
import asts.core.Manip._
import asts.fol.Trees._

object ConjunctiveNormalForm {

  def apply(formula: Formula): (Set[Set[Literal]], Int, Map[Formula, Int]) = {
    import scala.collection.mutable.HashMap
    import scala.collection.mutable.ListBuffer

    trait LiteralID {
      private var counter = -1
      def next = {
        counter += 1
        counter
      }

      def count = counter + 1

      def reset = {
        counter = -1
      }
    }
    object PropLiteralID extends LiteralID

    val constraints = new ListBuffer[Set[Literal]]
    var varToLiteral = new HashMap[Formula, Int]()

    //
    // Representative variables of compound subformulas (And, Or, Implies,
    // Iff). Without memoizing them, a subformula occurring several times in
    // the formula, such as the same conjunction used in different generated
    // clauses, would get a separate variable and defining clauses for each
    // occurrence instead of sharing one.
    //
    val compoundToLiteral = new HashMap[Formula, Int]()

    //
    // Reuses the representative of a subformula if one exists, which relies
    // on the structural equality of the Formula case classes. Otherwise a
    // new representative is created together with the constraints that
    // define it.
    //
    def rec(form: Formula): Literal = form match {
      case p@PropositionalVariable(_) => varToLiteral.get(p) match {
        case Some(repr) => new Literal(repr, true)
        case None => {
          val repr = PropLiteralID.next
          varToLiteral(p) = repr
          new Literal(repr, true)
        }
      }

      //
      // A negation needs no variable of its own, because the literal of the
      // negated subformula with the opposite polarity represents it. A variable
      // for each negation would add a variable and two defining clauses for
      // every negated subformula.
      //
      case Not(f) => rec(f).neg

      case _ => compoundToLiteral.get(form) match {
        case Some(repr) => new Literal(repr, true)
        case None => {
          val repr = form match {
            case And(fs) => {
              val r = PropLiteralID.next
              val fsRepr = fs.map(f => rec(f))
              for(fRepr <- fsRepr)
                constraints += Set(new Literal(r, false), fRepr)
              constraints += (new Literal(r, true) :: fsRepr.map(_.neg)).toSet
              r
            }
            case Or(fs) => {
              val r = PropLiteralID.next
              val fsRepr = fs.map(f => rec(f))
              for(fRepr <- fsRepr)
                constraints += Set(new Literal(r, true), fRepr.neg)
              constraints += (new Literal(r, false) :: fsRepr).toSet
              r
            }
            case Implies(f1, f2) => {
              val r = PropLiteralID.next
              val f1Repr = rec(f1)
              val f2Repr = rec(f2)
              constraints += Set(new Literal(r, false), f1Repr.neg, f2Repr)
              constraints += Set(new Literal(r, true), f1Repr)
              constraints += Set(new Literal(r, true), f2Repr.neg)
              r
            }
            case Iff(f1, f2) => {
              val r = PropLiteralID.next
              val f1Repr = rec(f1)
              val f2Repr = rec(f2)
              constraints += Set(new Literal(r, false), f1Repr.neg, f2Repr)
              constraints += Set(new Literal(r, false), f1Repr, f2Repr.neg)
              constraints += Set(new Literal(r, true), f1Repr.neg, f2Repr.neg)
              constraints += Set(new Literal(r, true), f1Repr, f2Repr)
              r
            }
            case _ => sys.error("Unhandled case in ConjunctiveNormalForm: " + form)
          }
          compoundToLiteral(form) = repr
          new Literal(repr, true)
        }
      }
    }

    //
    // Each conjunct of the formula in the form of a clause (a disjunction, an
    // implication, or a negated conjunction) becomes one clause, in which only
    // compound subformulas are replaced by their representatives. A
    // representative for each conjunct would turn a formula in conjunctive
    // normal form into one several times larger. Empty conjunctions and
    // disjunctions keep their representative, because the solver does not
    // accept an empty clause.
    //
    def addClausesOf(form: Formula): Unit = form match {
      case And(fs) if fs.nonEmpty => fs.foreach(addClausesOf)
      case Not(Or(fs)) if fs.nonEmpty => fs.foreach(f => addClausesOf(Not(f)))
      case Not(Not(f)) => addClausesOf(f)
      case Not(Implies(f1, f2)) => addClausesOf(f1); addClausesOf(Not(f2))
      case Or(fs) if fs.nonEmpty => constraints += fs.map(rec).toSet
      case Not(And(fs)) if fs.nonEmpty => constraints += fs.map(f => rec(f).neg).toSet
      case Implies(f1, f2) => constraints += Set(rec(f1).neg, rec(f2))
      case _ => constraints += Set(rec(form))
    }

    addClausesOf(formula)

    (constraints.toSet, PropLiteralID.count, varToLiteral.toMap)
  }

}
