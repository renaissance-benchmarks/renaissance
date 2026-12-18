package cafesat
package api

import Formulas._

import asts.core.NameScope
import asts.core.NameScope.Implicits.global
import asts.fol.Trees.{Or, And, freshPropositionalVariable}

import scala.language.implicitConversions

/** Contains helper functions for building [[Formulas.Formula Formula]].
  *
  * The basic building blocks of formulas are true/false literals and propositional
  * variables. You get a [[Formulas.PropVar PropVar]] with [[FormulaBuilder.propVar propVar]] and
  * [[FormulaBuilder.bool2formula bool2formula]] provides an implicit conversion from `Boolean`
  * to [[Formulas.True True]]/[[Formulas.False False]].
  *
  * Once you have a [[Formulas.Formula Formula]] instance, you can combine it using its methods
  * matching regular boolean operators. You can also use n-ary combinators 
  * [[FormulaBuilder.or or]] and [[FormulaBuilder.and and]].

  * {{{
  * import Formulas._
  * import FormulaBuilder._
  *
  * val a: PropVar = propVar("a")
  * val b: PropVar = propVar("b")
  * val f: Formula = and(a, (!a || b), (!b || false))
  * }}}
  */
object FormulaBuilder {

  /** Builds a disjunction of formulas.
    *
    * @param fs sequence of formulas to be combined
    * @return a new Formula instance that represents the disjunction of the input formulas
    */
  def or(fs: Formula*): Formula = new Formula(Or(fs.map(_.formula).toList))

  /** Builds a conjunction of formulas.
    *
    * @param fs sequence of formulas to be combined
    * @return a new Formula instance that represents the conjunction of the input formulas
    */
  def and(fs: Formula*): Formula = new Formula(And(fs.map(_.formula).toList))

  /** Returns the formula representation of a `Boolean`.
    *
    * @param b a Boolean literal to wrap into a formula
    * @return [[Formulas.True]] if input is `true` and [[Formulas.False]] if input is `false`
    */
  implicit def bool2formula(b: Boolean): Formula = if(b) True else False
  implicit def boolList2formulaList(bs: List[Boolean]): List[Formula] = bs.map(b => if(b) True else False)

  /** Returns the formula representation of a propositional variable.
    *
    * The propositional variable is '''always fresh''' and unique, there is no need to use
    * a different name for different invocations. You need to maintain a pointer to the
    * returned instance if you want to refer to it later in your code.
    *
    * @param prefix a String prefix to the name of that variable
    * @return A fresh and unique propositional variable with a name starting with `prefix`
    */
  def propVar(prefix: String = "P"): PropVar = new PropVar(freshPropositionalVariable(prefix))

}

/** Creates propositional variables with names numbered from zero in a scope
  * of the builder, so that building the same formula with a new builder
  * produces the same names. Variables of different builders are different
  * even when their names are equal.
  */
final class FormulaBuilder {

  private val scope = new NameScope

  /** Returns a new propositional variable with a name starting with `prefix`. */
  def propVar(prefix: String = "P"): PropVar = new PropVar(freshPropositionalVariable(prefix)(scope))

}
