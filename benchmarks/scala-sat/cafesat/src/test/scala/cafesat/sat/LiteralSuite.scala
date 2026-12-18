package cafesat.sat

import org.scalatest.funsuite.AnyFunSuite

class LiteralSuite extends AnyFunSuite {

  test("negation of a literal has the same variable and the opposite polarity") {
    for (polarity <- List(true, false)) {
      val literal = new Literal(3, polarity)
      assert(literal.neg.getID === literal.getID)
      assert(literal.neg.polarity === !polarity)
    }
  }

  test("negating a literal twice results in an equal literal") {
    val literal = new Literal(3, false)
    assert(literal.neg.neg === literal)
  }

  test("positive literal of a literal has the same variable and positive polarity") {
    for (polarity <- List(true, false)) {
      val literal = new Literal(3, polarity)
      assert(literal.pos.getID === literal.getID)
      assert(literal.pos.polarity)
    }
  }

  test("positive literal of a positive literal is the literal itself") {
    val literal = new Literal(3, true)
    assert(literal.pos eq literal)
  }

}
