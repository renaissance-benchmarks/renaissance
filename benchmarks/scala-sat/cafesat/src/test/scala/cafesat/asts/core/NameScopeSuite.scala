package cafesat.asts.core

import Trees._

import org.scalatest.funsuite.AnyFunSuite

class NameScopeSuite extends AnyFunSuite {

  private val sort = Sort("S", Nil)

  private def namesOf(scope: NameScope): List[String] =
    List("P", "Q", "P").map(prefix => scope.freshPredicateSymbol(prefix, Nil).name)

  //
  // A variable, a function symbol and a predicate symbol with the same name
  // prefix from each of the given scopes.
  //
  private def symbolsOf(scopes: NameScope*): List[List[Any]] =
    scopes.toList.map(scope => List(
      scope.freshVariable("x", sort),
      scope.freshFunctionSymbol("f", Nil, sort),
      scope.freshPredicateSymbol("P", Nil)
    ))

  test("new scopes produce the same names in the same order") {
    assert(namesOf(new NameScope) === namesOf(new NameScope))
  }

  test("names of one scope are distinct") {
    val names = namesOf(new NameScope)
    assert(names.distinct === names)
  }

  test("symbols with the same name from different scopes are different") {
    val List(symbols, others) = symbolsOf(new NameScope, new NameScope): @unchecked
    for ((symbol, other) <- symbols.zip(others)) {
      assert(symbol.toString === other.toString)
      assert(symbol !== other)
    }
  }

  test("hash code of a symbol does not depend on the identity of its scope") {
    val List(symbols, others) = symbolsOf(new NameScope, new NameScope): @unchecked
    assert(symbols.map(_.hashCode) === others.map(_.hashCode))
  }

  test("symbol constructed without a scope does not compile unless the global scope is imported") {
    assertDoesNotCompile("""PredicateSymbol("P", Nil)""")
    assertCompiles("""{ import NameScope.Implicits.global; PredicateSymbol("P", Nil) }""")
  }

  test("symbol constructed with the global scope imported is the global symbol with the same name") {
    import NameScope.Implicits.global
    val List(List(variable: Variable, function: FunctionSymbol, predicate: PredicateSymbol)) =
      symbolsOf(NameScope.Global): @unchecked
    assert(Variable(variable.name, sort) === variable)
    assert(FunctionSymbol(function.name, Nil, sort) === function)
    assert(PredicateSymbol(predicate.name, Nil) === predicate)
  }

  test("symbol made new from a symbol of a scope is in the same scope") {
    val scope = new NameScope
    val List(List(variable: Variable, function: FunctionSymbol, predicate: PredicateSymbol)) =
      symbolsOf(scope): @unchecked
    assert(freshVariable(variable).scope eq scope)
    assert(freshFunctionSymbol(function).scope eq scope)
    assert(freshPredicateSymbol(predicate).scope eq scope)
  }

}
