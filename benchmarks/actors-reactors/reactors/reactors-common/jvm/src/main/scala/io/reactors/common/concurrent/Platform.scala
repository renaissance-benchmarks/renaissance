package io.reactors.common.concurrent



import java.lang.reflect.Field
import sun.misc.Unsafe



object Platform {
  val unsafe = {
    val unsafeInstanceField = classOf[Unsafe].getDeclaredField("theUnsafe")
    unsafeInstanceField.setAccessible(true)
    unsafeInstanceField.get(null).asInstanceOf[Unsafe]
  }

  implicit def globalExecutionContext: scala.concurrent.ExecutionContext =
    scala.concurrent.ExecutionContext.Implicits.global

  /** `Thread.getId` is deprecated in favor of `Thread.threadId`, added in Java
   *  19. Because we support older Java versions, we keep using `getId` in this
   *  one place, so the build reports a single deprecation warning.
   */
  def currentThreadId: Long = Thread.currentThread.getId

  /*
   * `Unsafe.objectFieldOffset(Field)` is deprecated in favor of VarHandle, added
   * in Java 9. Switching to VarHandle would mean rewriting the CAS code that uses
   * these offsets, not just this lookup. For now we keep using the deprecated method
   * through this one place, earning only a single deprecation warning.
   */
  def objectFieldOffset(field: Field): Long = unsafe.objectFieldOffset(field)
}
