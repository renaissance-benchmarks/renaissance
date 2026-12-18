package cafesat

import scala.collection.mutable.LinkedHashMap

/** A registry of nested stopwatches. Stopwatches form a tree in which nested
  * stopwatches are created from the stopwatch that encloses them or retrieved
  * via dot-separated names (similar to loggers). Their values are reported in
  * the order of creation, relative to the enclosing stopwatch.
  */
final class StopWatches {

  private val rootsByName: LinkedHashMap[String, StopWatch] = new LinkedHashMap

  def apply(qualifiedName: String): StopWatch = {
    val names = qualifiedName.split('.').toList
    val root = rootsByName.getOrElseUpdate(names.head, new StopWatch(names.head, None))
    names.tail.foldLeft(root)((stopWatch, name) => stopWatch.nested(name))
  }

  def percents: Map[String, Double] = {
    val timedRoots = timedStopWatches(rootsByName.values.toList)
    sharesOf(timedRoots, timedRoots.map(_.seconds).sum).toMap
  }

  /** Returns the times of the stopwatches as an indented tree for printing. */
  def report: List[String] = {
    val timedRoots = timedStopWatches(rootsByName.values.toList)
    linesOf(timedRoots, None, timedRoots.map(_.seconds).sum, "")
  }

  //
  // Retrieving a stopwatch by its qualified name creates the enclosing stopwatches
  // that do not exist yet. Untimed (zero elapsed time) stopwatches are replaced by
  // the timed stopwatches they enclose to avoid reporting time relative to zero.
  //
  private def timedStopWatches(stopWatches: List[StopWatch]): List[StopWatch] =
    stopWatches.flatMap(stopWatch =>
      if(stopWatch.isTimed) List(stopWatch) else timedStopWatches(stopWatch.nestedStopWatches)
    )

  private def sharesOf(stopWatches: List[StopWatch], enclosingSeconds: Double): List[(String, Double)] =
    stopWatches.flatMap(stopWatch =>
      (stopWatch.qualifiedName, stopWatch.seconds/enclosingSeconds*100) ::
        sharesOf(timedStopWatches(stopWatch.nestedStopWatches), stopWatch.seconds)
    )

  private def linesOf(stopWatches: List[StopWatch], enclosing: Option[StopWatch], enclosingSeconds: Double, indent: String): List[String] =
    stopWatches.flatMap(stopWatch =>
      line(indent, stopWatch.nameWithin(enclosing), stopWatch.seconds, stopWatch.seconds/enclosingSeconds*100) ::
        linesBelow(stopWatch, indent + "  ")
    )

  private def linesBelow(enclosing: StopWatch, indent: String): List[String] = {
    val enclosed = timedStopWatches(enclosing.nestedStopWatches)
    if(enclosed.isEmpty) {
      Nil
    } else {
      val restSeconds = enclosing.seconds - enclosed.map(_.seconds).sum
      linesOf(enclosed, Some(enclosing), enclosing.seconds, indent) :+
        line(indent, "(rest)", restSeconds, restSeconds/enclosing.seconds*100)
    }
  }

  private def line(indent: String, label: String, seconds: Double, percent: Double): String =
    f"$indent$label: $seconds%.3f sec ($percent%.1f%%)"

}

final class StopWatch private[cafesat] (val name: String, val enclosing: Option[StopWatch]) {

  private val nestedByName: LinkedHashMap[String, StopWatch] = new LinkedHashMap

  private var elapsed: Long = 0

  /** Returns the stopwatch nested in this one with the given name, created on first use. */
  def nested(name: String): StopWatch =
    nestedByName.getOrElseUpdate(name, new StopWatch(name, Some(this)))

  /** Returns the stopwatch with the given dot-separated name relative to this
    * one, created on first use.
    */
  def apply(relativeName: String): StopWatch =
    relativeName.split('.').foldLeft(this)((stopWatch, name) => stopWatch.nested(name))

  def nestedStopWatches: List[StopWatch] = nestedByName.values.toList

  def qualifiedName: String = nameWithin(None)

  /** Returns the name of the stopwatch relative to the given outer stopwatch,
    * or its qualified name without one.
    */
  def nameWithin(outer: Option[StopWatch]): String = enclosing match {
    case Some(enclosingStopWatch) if enclosing != outer => enclosingStopWatch.nameWithin(outer) + "." + name
    case _ => name
  }

  def isTimed: Boolean = elapsed > 0

  def time[A](code: => A): A = {
    val timeBegin = System.nanoTime
    val res: A = code
    val timeElapsed = System.nanoTime - timeBegin
    elapsed += timeElapsed
    res
  }

  def seconds: Double = elapsed/1e9
  def nano: Long = elapsed

  def reset() : Unit = {
    elapsed = 0
  }

}
