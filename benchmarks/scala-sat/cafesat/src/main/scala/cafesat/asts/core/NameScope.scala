package cafesat.asts.core

import Trees.{FunctionSymbol, PredicateSymbol, Sort, Variable}

/** A scope for numbered names, starting from zero. Allows creating variables
  * and other symbols without global counters shared between different solver
  * instances. To avoid clashes, variables and symbols keep the scope so that
  * symbols with equal names but different scopes are considered different.
  * In addition, the same construction produces the same names every time
  * without clashing with the names of other scopes.
  *
  * New names differ from the other new names of the scope, but can be equal
  * to a name given explicitly in the scope, such as that of
  * `PropositionalVariable("P_0")` in the global scope.
  */
final class NameScope {

  private var variableCount = 0

  private var functionSymbolCount = 0

  private var predicateSymbolCount = 0

  def freshVariable(prefix: String, sort: Sort): Variable = {
    val name = prefix + "_" + variableCount
    variableCount += 1
    Variable(name, sort)(this)
  }

  def freshFunctionSymbol(prefix: String, argSorts: List[Sort], returnSort: Sort): FunctionSymbol = {
    val name = prefix + "_" + functionSymbolCount
    functionSymbolCount += 1
    FunctionSymbol(name, argSorts, returnSort)(this)
  }

  def freshPredicateSymbol(prefix: String, argSorts: List[Sort]): PredicateSymbol = {
    val name = prefix + "_" + predicateSymbolCount
    predicateSymbolCount += 1
    PredicateSymbol(name, argSorts)(this)
  }

}

object NameScope {

  /** The scope of the names given explicitly and of the names numbered globally. */
  val Global: NameScope = new NameScope

  /** Provides the global scope as the implicit scope for code that imports it. */
  object Implicits {

    implicit val global: NameScope = Global

  }

}
