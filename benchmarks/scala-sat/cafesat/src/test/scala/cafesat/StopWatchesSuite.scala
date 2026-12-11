package cafesat

import org.scalatest.funsuite.AnyFunSuite

class StopWatchesSuite extends AnyFunSuite {

  private def busy(): Unit = Thread.sleep(2)

  test("a nested stopwatch is relative to the stopwatch enclosing it") {
    val stopWatches = new StopWatches
    val search = stopWatches("search")
    val backtrack = search.nested("backtrack")
    search.time { busy(); backtrack.time { busy() } }

    val percents = stopWatches.percents
    assert(percents("search.backtrack") === backtrack.seconds / search.seconds * 100)
    assert(percents("search") === 100.0)
  }

  test("an untimed stopwatch is left out and the stopwatches nested in it are relative to the one enclosing it") {
    val stopWatches = new StopWatches
    val search = stopWatches("search")
    val analysis = stopWatches("search.backtrack.analysis")
    search.time { busy(); analysis.time { busy() } }

    val percents = stopWatches.percents
    assert(!percents.contains("search.backtrack"))
    assert(percents("search.backtrack.analysis") === analysis.seconds / search.seconds * 100)
  }

  test("a qualified name retrieves the same stopwatch as nesting by each of its names") {
    val stopWatches = new StopWatches
    val analysis = stopWatches("search.backtrack.analysis")
    assert(analysis eq stopWatches("search").nested("backtrack").nested("analysis"))
    assert(analysis eq stopWatches("search")("backtrack.analysis"))
    assert(analysis.qualifiedName === "search.backtrack.analysis")
  }

  test("a name within an outer stopwatch leaves out the names of the outer stopwatches") {
    val stopWatches = new StopWatches
    val analysis = stopWatches("search.backtrack.analysis")
    assert(analysis.nameWithin(Some(stopWatches("search"))) === "backtrack.analysis")
    assert(analysis.nameWithin(None) === "search.backtrack.analysis")
  }

  test("top-level stopwatches are relative to their sum") {
    val stopWatches = new StopWatches
    val first = stopWatches("first")
    val second = stopWatches("second")
    first.time { busy() }
    second.time { busy() }

    val percents = stopWatches.percents
    assert(percents("first") === first.seconds / (first.seconds + second.seconds) * 100)
    assert(math.abs(percents("first") + percents("second") - 100) < 1e-9)
  }

  test("nested stopwatches are listed in the order of creation") {
    val stopWatches = new StopWatches
    val names = List("deduce", "decide", "backtrack")
    names.foreach(name => stopWatches("search").nested(name))
    assert(stopWatches("search").nestedStopWatches.map(_.name) === names)
  }

  test("stopwatches of different registries are distinct") {
    assert(!((new StopWatches)("search") eq (new StopWatches)("search")))
  }

}
