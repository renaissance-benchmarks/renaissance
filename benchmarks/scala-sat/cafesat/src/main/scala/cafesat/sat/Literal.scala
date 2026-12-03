package cafesat.sat

// Invariant: different literal types are stored in different id intervals

// actualType is necessary because Literal can't be inherited, due to Set
// invariance (when using Set[Set[Literal]] as CNF)
class Literal(private val id: Int, private var offset: Int, val polInt: Int, val actualType: LiteralType) {
  require(id >= 0)

  def this(id: Int, polarity: Boolean, actualType: LiteralType = PropLiteral) = this(id, 0, if(polarity) 1 else 0, actualType)

  def this(id: Int, actualType: LiteralType) = this(id, 0, 0, actualType)

  def polarity = polInt == 1

  lazy val pos = new Literal(this.id, this.offset, 1, this.actualType) // TODO this is polluting

  def neg: Literal = new Literal(id, offset, 1 - polInt, actualType)

  // getId must be extended when there are more LiteralType
  def getID = id + offset

  def setOffset(offset: Int): Unit = {
    this.offset = offset
  }

  override def toString: String = (if(!polarity) "-" else "") + "v" + getID

  //
  // Value equality keeps the order of clauses and literals the same every time
  // the same formula is converted.
  //
  override def equals(other: Any): Boolean = other match {
    case that: Literal =>
      id == that.id && offset == that.offset && polInt == that.polInt && actualType == that.actualType
    case _ => false
  }

  override def hashCode: Int = 31 * (31 * (31 * id + offset) + polInt) + actualType.hashCode

}

sealed trait LiteralType
case object TLiteral extends LiteralType
case object PropLiteral extends LiteralType

