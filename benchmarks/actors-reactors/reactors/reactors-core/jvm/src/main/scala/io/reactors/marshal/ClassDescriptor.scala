package io.reactors
package marshal



import java.lang.reflect.{Field, Modifier}
import java.util.{Arrays, Comparator}
import java.util.concurrent.locks.ReentrantReadWriteLock
import io.reactors.common.{BloomMap, concurrent}
import scala.collection.mutable



class ClassDescriptor(
  val klazz: Class[_],
  val fields: Array[FieldDescriptor],
  val module: AnyRef
)


class FieldDescriptor(val field: Field) {
  val offset = concurrent.Platform.objectFieldOffset(field)
  val isFinal = Modifier.isFinal(field.getType.getModifiers)
  val tag = {
    val tpe = field.getType
    val tagMask = {
      if (tpe.isPrimitive) {
        tpe match {
          case Platform.Reflect.intClass =>
            0x01
          case Platform.Reflect.longClass =>
            0x02
          case Platform.Reflect.doubleClass =>
            0x03
          case Platform.Reflect.floatClass =>
            0x04
          case Platform.Reflect.byteClass =>
            0x05
          case Platform.Reflect.booleanClass =>
            0x06
          case Platform.Reflect.charClass =>
            0x07
          case Platform.Reflect.shortClass =>
            0x08
        }
      } else if (tpe.isArray) {
        tpe.getComponentType match {
          case Platform.Reflect.intClass =>
            0x11
          case Platform.Reflect.longClass =>
            0x12
          case Platform.Reflect.doubleClass =>
            0x13
          case Platform.Reflect.floatClass =>
            0x14
          case Platform.Reflect.byteClass =>
            0x15
          case Platform.Reflect.booleanClass =>
            0x16
          case Platform.Reflect.charClass =>
            0x17
          case Platform.Reflect.shortClass =>
            0x18
          case _ =>
            0x1a
        }
      } else {
        0x0a
      }
    }
    tagMask
  }
}


object ClassDescriptor {
  /** Synchronizes access to [[classCache]]. The write lock is acquired only
   *  on cache miss, all other accesses use the read lock. Reading under lock
   *  is necessary to maintain proper happens-before between put() in one
   *  thread and a later get() in another.
   */
  private val cacheLock = new ReentrantReadWriteLock()
  private val classCache = new BloomMap[Class[_], ClassDescriptor]

  /** Returns the ClassDescriptor for the given class, computing and caching
   *  it on first request.
   */
  def computeIfAbsent(klazz: Class[_]): ClassDescriptor = {
    cacheLock.readLock.lock()
    val cached = try {
      classCache.get(klazz)
    } finally {
      cacheLock.readLock.unlock()
    }

    if (cached != null) {
      cached
    } else {
      // Build the class descriptor on cache miss.
      val created = compute(klazz)

      cacheLock.writeLock.lock()
      try {
        // Re-check in case another thread updated the cache.
        val existing = classCache.get(klazz)
        if (existing != null) {
          existing
        } else {
          classCache.put(klazz, created)
          created
        }
      } finally {
        cacheLock.writeLock.unlock()
      }
    }
  }

  /** Reflectively derives a ClassDescriptor for the given class.
   *
   *  This method always recomputes the descriptor. Callers needing this
   *  repeatedly should go through [[computeIfAbsent]] which caches the result.
   */
  private def compute(klazz: Class[_]): ClassDescriptor = {
    if (!canBeMarshaled(klazz)) {
      throw new IllegalArgumentException(s"Class $klazz cannot be marshaled")
    }

    val ownFields = klazz.getDeclaredFields
    val moduleInstance = ownFields.find(_.getName == "MODULE$").map(_.get(null)).orNull

    val fields = mutable.ArrayBuffer[Field]()
    fields ++= ownFields.filter(isMarshalableField)

    var ancestor: Class[_] = klazz.getSuperclass
    while (ancestor != null) {
      fields ++= ancestor.getDeclaredFields.filter(isMarshalableField)
      ancestor = ancestor.getSuperclass
    }

    for (field <- fields) {
      field.setAccessible(true)
    }

    val fieldDescriptors = fields.map(f => new FieldDescriptor(f)).toArray
    Arrays.sort(fieldDescriptors, fieldComparator)

    new ClassDescriptor(klazz, fieldDescriptors, moduleInstance)
  }

  private def canBeMarshaled(cls: Class[_]): Boolean = {
    val isOk =
      classOf[Marshalee].isAssignableFrom(cls) ||
        classOf[Marshalable].isAssignableFrom(cls) ||
        classOf[java.io.Serializable].isAssignableFrom(cls) ||
        cls.isPrimitive ||
        cls.isArray
    isOk
  }

  private val isMarshalableField: Field => Boolean = f => {
    !Modifier.isTransient(f.getModifiers) && !Modifier.isStatic(f.getModifiers)
  }

  private val fieldComparator = new Comparator[FieldDescriptor] {
    def compare(x: FieldDescriptor, y: FieldDescriptor): Int =
      x.field.toString.compareTo(y.field.toString)
  }
}
