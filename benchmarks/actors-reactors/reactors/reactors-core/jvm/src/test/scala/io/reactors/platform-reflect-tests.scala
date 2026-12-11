package io.reactors



import io.reactors.marshal.ClassDescriptor
import io.reactors.marshal.Marshalee
import java.util.concurrent.CyclicBarrier
import java.util.concurrent.ConcurrentLinkedQueue
import org.scalatest.funsuite.AnyFunSuite



class PlatformReflectTest extends AnyFunSuite {
  test("concurrent descriptorOf calls for several classes agree on one descriptor each") {
    val classes = Seq(
      classOf[ReflectTestClassA],
      classOf[ReflectTestClassB],
      classOf[ReflectTestClassC],
      classOf[ReflectTestClassD]
    )

    val threadCount = 16
    val results = new ConcurrentLinkedQueue[(Class[_], ClassDescriptor)]
    val errors = new ConcurrentLinkedQueue[Throwable]
    val barrier = new CyclicBarrier(threadCount)

    val threads = (0 until threadCount).map { _ =>
      new Thread {
        override def run(): Unit = {
          try {
            barrier.await()

            for (_ <- 0 until 50; klazz <- classes) {
              results.add((klazz, ClassDescriptor.computeIfAbsent(klazz)))
            }
          } catch {
            case t: Throwable => errors.add(t)
          }
        }
      }
    }

    threads.foreach(_.start())
    threads.foreach(_.join())

    assert(errors.isEmpty, s"descriptorOf raised: ${errors.toArray.toSeq}")

    val byClass = results.toArray.toSeq
      .asInstanceOf[Seq[(Class[_], ClassDescriptor)]]
      .groupBy(_._1)

    assert(byClass.keySet == classes.toSet)
    for ((klazz, entries) <- byClass) {
      val descriptors = entries.map(_._2)
      assert(descriptors.forall(_ eq descriptors.head),
        s"different threads observed different ClassDescriptor instances for $klazz")
    }
  }
}


class ReflectTestClassA(val x: Int) extends Marshalee
class ReflectTestClassB(val x: Long) extends Marshalee
class ReflectTestClassC(val x: String) extends Marshalee
class ReflectTestClassD(val x: Int, val y: String) extends Marshalee
