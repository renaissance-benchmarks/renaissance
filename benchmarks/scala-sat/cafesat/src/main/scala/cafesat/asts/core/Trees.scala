package cafesat.asts.core

object Trees {

  //
  // Predicate symbols, function symbols and variables expect the scope of their
  // name to be provided through the second parameter list. The scope is ignored
  // in pattern matching and is excluded from the hash code, so that hash codes,
  // and with them the order of hashed collections, do not depend on the scope.
  // Equality includes the scope, so that symbols with equal names from different
  // scopes are different.
  //
  // The scope is an implicit parameter, so that code importing the global scope
  // from NameScope.Implicits can construct symbols in the global scope without
  // having to provide it explicitly.
  //
  final case class PredicateSymbol(name: String, argSorts: List[Sort])(implicit val scope: NameScope) {
    override def equals(other: Any): Boolean = other match {
      case that: PredicateSymbol => name == that.name && argSorts == that.argSorts && (scope eq that.scope)
      case _ => false
    }
  }

  final case class FunctionSymbol(name: String, argSorts: List[Sort], returnSort: Sort)(implicit val scope: NameScope) {
    override def equals(other: Any): Boolean = other match {
      case that: FunctionSymbol =>
        name == that.name && argSorts == that.argSorts && returnSort == that.returnSort && (scope eq that.scope)
      case _ => false
    }
  }

  final case class ConnectiveSymbol(name: String, arity: Int)
  final case class QuantifierSymbol(name: String)
  final case class TermQuantifierSymbol(name: String, argSorts: List[Sort], returnSort: Sort)

  final case class Sort(name: String, subSorts: List[Sort])

  sealed abstract class Term {
    val sort: Sort 

    override def toString = PrettyPrinter(this)
  }

  final case class FunctionApplication(fSymbol: FunctionSymbol, terms: List[Term]) extends Term {
    require(terms.size == fSymbol.argSorts.size)
    terms.zip(fSymbol.argSorts).foreach(c => c match {
      case (t,s) => require(t.sort == s)
    })

    val sort = fSymbol.returnSort

  }

  final case class Variable(name: String, sort: Sort)(implicit val scope: NameScope) extends Term {
    override def equals(other: Any): Boolean = other match {
      case that: Variable => name == that.name && sort == that.sort && (scope eq that.scope)
      case _ => false
    }
  }

  final case class ITE(condition: Formula, thenTerm: Term, elseTerm: Term) extends Term {
    require(thenTerm.sort == elseTerm.sort)
    val sort = thenTerm.sort
  }

  final case class TermQuantifierApplication(symbol: TermQuantifierSymbol, variable: Variable, terms: List[Term]) extends Term {
    require(terms.size == symbol.argSorts.size)
    terms.zip(symbol.argSorts).foreach(c => c match {
      case (t,s) => require(t.sort == s)
    })
    val sort = symbol.returnSort
  }

  sealed abstract class Formula {
    override def toString = PrettyPrinter(this)
  }

  final case class PredicateApplication(symbol: PredicateSymbol, terms: List[Term]) extends Formula 
  final case class ConnectiveApplication(symbol: ConnectiveSymbol, formulas: List[Formula]) extends Formula {
    require(symbol.arity >= 0 && symbol.arity == formulas.size)
  }
  final case class QuantifierApplication(symbol: QuantifierSymbol, variable: Variable, formula: Formula) extends Formula

  def freshFunctionSymbol(prefix: String, argSorts: List[Sort], returnSort: Sort)(implicit scope: NameScope): FunctionSymbol =
    scope.freshFunctionSymbol(prefix, argSorts, returnSort)

  def freshFunctionSymbol(prefix: FunctionSymbol): FunctionSymbol =
    freshFunctionSymbol(prefix.name, prefix.argSorts, prefix.returnSort)(prefix.scope)

  def freshPredicateSymbol(prefix: String, argSorts: List[Sort])(implicit scope: NameScope): PredicateSymbol =
    scope.freshPredicateSymbol(prefix, argSorts)

  def freshPredicateSymbol(prefix: PredicateSymbol): PredicateSymbol =
    freshPredicateSymbol(prefix.name, prefix.argSorts)(prefix.scope)

  def freshVariable(prefix: String, sort: Sort)(implicit scope: NameScope): Variable =
    scope.freshVariable(prefix, sort)

  def freshVariable(prefix: Variable): Variable =
    freshVariable(prefix.name, prefix.sort)(prefix.scope)

}
