package io.reactors
package debugger



import io.reactors.concurrent.Frame



/** A debugger API implementation that ignores all debugger actions.
 */
class ZeroDebugApi(val system: ReactorSystem) extends DebugApi {
  def isEnabled = false

  def eventSent[@spec(Int, Long, Double) T](c: Channel[T], x: T): Unit = {
  }

  def eventDelivered[@spec(Int, Long, Double) T](c: Channel[T], x: T): Unit = {
  }

  def reactorStarted(f: Frame): Unit = {
  }

  def reactorScheduled(r: Reactor[_]): Unit = {
  }

  def reactorPreempted(r: Reactor[_]): Unit = {
  }

  def reactorDied(r: Reactor[_]): Unit = {
  }

  def reactorTerminated(r: Reactor[_]): Unit = {
  }

  def connectorOpened[T](c: Connector[T]): Unit = {
  }

  def connectorSealed[T](c: Connector[T]): Unit = {
  }

  def log(x: Any): Unit ={
  }

  def shutdown(): Unit = {
  }
}
