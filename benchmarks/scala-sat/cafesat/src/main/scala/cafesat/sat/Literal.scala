package cafesat.sat

// Invariant: different literal types are stored in different id intervals

// actualType is necessary because Literal can't be inherited, due to Set
// invariance (when using Set[Set[Literal]] as CNF)
class Literal(private val id: Int, val polInt: Int, val actualType: LiteralType) {
  require(id >= 0)

  def this(id: Int, polarity: Boolean, actualType: LiteralType = PropLiteral) = this(id, if(polarity) 1 else 0, actualType)

  def this(id: Int, actualType: LiteralType) = this(id, 0, actualType)

  def polarity = polInt == 1

  def pos: Literal = if (polarity) this else new Literal(id, 1, actualType)

  def neg: Literal = new Literal(id, 1 - polInt, actualType)

  // getId must be extended when there are more LiteralType
  def getID = id

  override def toString: String = (if(!polarity) "-" else "") + "v" + getID

  //
  // Value equality keeps the order of clauses and literals the same every time
  // the same formula is converted.
  //
  override def equals(other: Any): Boolean = other match {
    case that: Literal =>
      id == that.id && polInt == that.polInt && actualType == that.actualType
    case _ => false
  }

  override def hashCode: Int = 31 * (31 * id + polInt) + actualType.hashCode

}

sealed trait LiteralType
case object TLiteral extends LiteralType
case object PropLiteral extends LiteralType

