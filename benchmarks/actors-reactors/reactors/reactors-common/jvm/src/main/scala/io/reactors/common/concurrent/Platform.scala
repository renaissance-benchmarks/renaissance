package io.reactors.common.concurrent



import java.lang.invoke.{MethodHandle, MethodHandles, MethodType, VarHandle}
import java.lang.reflect.Field
import scala.reflect.ClassTag



object Platform {
  implicit def globalExecutionContext: scala.concurrent.ExecutionContext =
    scala.concurrent.ExecutionContext.Implicits.global

  /** `Thread.getId` is deprecated in favor of `Thread.threadId`, added in Java
   *  19. Because we support older Java versions, we keep using `getId` in this
   *  one place, so the build reports a single deprecation warning.
   */
  def currentThreadId: Long = Thread.currentThread.getId

  /** Returns a [[VarHandle]] for a given field. When created for a statically
   *  known field (class scope), the JIT can treat it as an effectively-constant
   *  value that can be folded into the generated machine code, which is on par
   *  with Unsafe performance-wise. When created dynamically per-instance, the
   *  performance is worse than Unsafe and using [[MethodHandle]] accessors is
   *  better than a [[VarHandle]], especially on writes.
   *
   *  NB: [[VarHandle]] cannot be used to set a final field even after it has
   *  been made accessible.
   */
  def declaredFieldHandle[T](name: String)(implicit tag: ClassTag[T]): VarHandle = {
    MethodHandles.privateLookupIn(
      tag.runtimeClass, MethodHandles.lookup()
    ).unreflectVarHandle(tag.runtimeClass.getDeclaredField(name))
  }

  def arrayHandle[T <: Array[_]](implicit tag: ClassTag[T]): VarHandle = {
    MethodHandles.arrayElementVarHandle(tag.runtimeClass)
  }

  private val baseLookup = MethodHandles.lookup()

  /** Returns a (getter, setter) pair of [[MethodHandle]] accessors for a field
   *  whose declaring class is not known until runtime (unlike
   *  [[declaredFieldHandle]]).
   *
   *  Both handles are adapted to take a plain Object receiver (callers only have
   *  an erased reference in hand) and a plain Object value (for reference fields
   *  only). Accessors for primitive fields retain the value type to avoid boxing.
   *
   *  A [[MethodHandle]] adapted once via `asType` and invoked with `invokeExact`
   *  stays fast regardless of how many declaring classes share the call site.
   */
  def fieldAccessors(field: Field): (MethodHandle, MethodHandle) = {
    val lookup = MethodHandles.privateLookupIn(field.getDeclaringClass, baseLookup)

    val rawGetter = lookup.unreflectGetter(field)
    val rawSetter = lookup.unreflectSetter(field)

    val valueType: Class[_] = {
      val fieldType: Class[_] = field.getType
      if (fieldType.isPrimitive) fieldType else classOf[Object]
    }

    (
      rawGetter.asType(MethodType.methodType(valueType, classOf[Object])),
      rawSetter.asType(MethodType.methodType(Void.TYPE, classOf[Object], valueType))
    )
  }
}
