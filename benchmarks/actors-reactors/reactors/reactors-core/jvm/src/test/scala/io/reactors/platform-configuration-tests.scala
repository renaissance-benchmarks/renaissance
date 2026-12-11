package io.reactors



import org.scalatest.funsuite.AnyFunSuite



class PlatformConfigurationTest extends AnyFunSuite {
  val nestedConfig = """
    pickler = "io.reactors.pickle.JavaSerialization"
    remote = {
      udp = {
        schema = "udp"
        transport = "io.reactors.remote.Udp"
        host = "localhost"
        port = 17771
      }
      tcp = {
        schema = "reactor.tcp"
        transport = "io.reactors.remote.Tcp"
        host = "localhost"
        port = 17775
      }
    }
  """

  test("parses scalar and nested configuration values") {
    val config = Platform.configurationFactory.parse(nestedConfig)
    assert(config.string("pickler") == "io.reactors.pickle.JavaSerialization")
    assert(config.string("remote.udp.schema") == "udp")
    assert(config.int("remote.udp.port") == 17771)
  }

  test("children returns every child under a path") {
    val config = Platform.configurationFactory.parse(nestedConfig)

    // Check completeness, children() does not promise specific order.
    assert(config.children("remote.udp") == Seq())
    val actual = config.children("remote").map { c =>
      (c.string("schema"), c.string("transport"), c.string("host"), c.int("port"))
    }.toSet
    val expected = Set(
      ("udp", "io.reactors.remote.Udp", "localhost", 17771),
      ("reactor.tcp", "io.reactors.remote.Tcp", "localhost", 17775)
    )
    assert(actual == expected)
  }
}
