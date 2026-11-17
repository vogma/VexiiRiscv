package vexiiriscv.test

import org.scalatest.funsuite.AnyFunSuite
import rvls.spinal.DummyBackend

import scala.collection.mutable.ArrayBuffer

class VectorTraceBufferTest extends AnyFunSuite {
  class Capture extends DummyBackend {
    val events = ArrayBuffer[String]()
    val data = ArrayBuffer[Array[Byte]]()
    override def deferVector(hart: Int, tag: Int): Unit = { events += s"defer $hart $tag" }
    override def writeVrfDeferred(hart: Int, tag: Int, reg: Int, mask: Array[Byte], bytes: Array[Byte]): Unit = {
      events += s"write $hart $tag $reg ${mask(0)} ${bytes(0)}"
      data += bytes.clone()
    }
    override def completeVector(hart: Int, tag: Int, vxsat: Int): Unit = { events += s"complete $hart $tag $vxsat" }
    override def deferVectorMemory(hart: Int, tag: Int): Unit = { events += s"memdefer $hart $tag" }
    override def loadDeferred(hart: Int, tag: Int, address: Long, len: Int, bytes: Array[Byte]): Unit = {
      events += s"load $tag $address $len ${bytes(0)}"
    }
    override def storeDeferred(hart: Int, tag: Int, id: Int, address: Long, len: Int, bytes: Array[Byte], mask: Array[Byte]): Unit = {
      events += s"store $tag $id $address $len ${bytes(0)} ${mask(0)}"
    }
    override def broadcastDeferred(hart: Int, tag: Int, id: Int): Unit = { events += s"broadcast $tag $id" }
    override def completeVectorMemory(hart: Int, tag: Int): Unit = { events += s"memcomplete $hart $tag" }
  }

  test("early writes and completion stay behind commit and keep immutable data") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(3, () => Seq(capture), 0, 1)
    val tag = buffer.accept()
    val mask = Array(1.toByte)
    val bytes = Array(42.toByte)
    buffer.write(tag, 8, mask, bytes)
    mask(0) = 0; bytes(0) = 99
    buffer.complete(tag, 1)
    buffer.tick(100)
    assert(capture.events.isEmpty)
    buffer.beforeCommit(tag)
    capture.events += "commit"
    assert(capture.events.toList == List("defer 3 0", "commit"))
    buffer.afterCommit(tag, 100)
    assert(capture.events.toList == List("defer 3 0", "commit", "write 3 0 8 1 42", "complete 3 0 1"))
    assert(!buffer.nonEmpty && buffer.writesBeforeCommit == 1 && buffer.completionsBeforeCommit == 1)
  }

  test("late completion is delivered only once both commit and execution finish") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(0, () => Seq(capture), 0, 2)
    val tag = buffer.accept()
    buffer.beforeCommit(tag)
    buffer.afterCommit(tag, 1)
    assert(buffer.nonEmpty)
    buffer.write(tag, 1, Array(1.toByte), Array(7.toByte))
    buffer.complete(tag, 0)
    buffer.tick(2)
    assert(capture.events.last == "complete 0 0 0")
    assert(buffer.writesBeforeCommit == 0 && buffer.completionsBeforeCommit == 0)
    intercept[NoSuchElementException] { buffer.complete(tag, 0) }
  }

  test("FIFO delays preserve more than sixteen tags without early emission") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(0, () => Seq(capture), 3000, 3)
    for(i <- 0 until 40) {
      val tag = buffer.accept()
      assert(tag == i)
      buffer.beforeCommit(tag)
      buffer.afterCommit(tag, 0)
      buffer.write(tag, 1, Array(1.toByte), Array(i.toByte))
      buffer.complete(tag, 0)
    }
    assert(buffer.maxLive == 40)
    buffer.drain()
    val completions = capture.events.filter(_.startsWith("complete")).map(_.split(" ")(2).toInt)
    assert(completions == (0 until 40))
    assert(capture.data.map(_(0).toInt) == (0 until 40))
    assert(buffer.accepted == buffer.completed && !buffer.nonEmpty)
  }

  test("end and observer drain reject unfinished or uncommitted effects") {
    val buffer = new VectorTraceBuffer(0, () => Nil, 0, 4)
    val tag = buffer.accept()
    buffer.complete(tag, 0)
    intercept[IllegalArgumentException] { buffer.drain() }
    buffer.beforeCommit(tag)
    intercept[IllegalArgumentException] { buffer.beforeCommit(tag) }
    intercept[IllegalArgumentException] { buffer.write(tag, 0, Array(1.toByte), Array(0.toByte)) }
    buffer.afterCommit(tag, 1)
    assert(!buffer.nonEmpty)
  }

  test("one memory report holds more than sixteen younger tags for ten thousand cycles") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(0, () => Seq(capture), 0, 5, firstMemoryHold = 10000)
    val memory = buffer.accept(memory = true)
    val bytes = Array(42.toByte)
    buffer.load(memory, 0x80000000L, bytes)
    bytes(0) = 99
    buffer.completeMemory(memory)
    buffer.beforeCommit(memory)
    capture.events += "commit"
    buffer.afterCommit(memory, 100)
    for(i <- 1 to 20) {
      val tag = buffer.accept()
      assert(tag == i)
      buffer.complete(tag, 0)
      buffer.beforeCommit(tag)
      buffer.afterCommit(tag, 100 + i)
    }
    buffer.tick(10099)
    assert(buffer.maxLive == 21 && !capture.events.exists(_.startsWith("load")))
    buffer.tick(10100)
    assert(capture.events.indexOf("load 0 2147483648 1 42") > capture.events.indexOf("commit"))
    assert(capture.events.filter(_.contains("complete")).head == "memcomplete 0 0")
    assert(!buffer.nonEmpty && buffer.accepted == 21 && buffer.completed == 21)
  }

  test("the pending cap fails instead of forcing early reports") {
    val buffer = new VectorTraceBuffer(0, () => Nil, 0, 6)
    for(i <- 0 until VectorTraceBuffer.pendingCap) assert(buffer.accept() == i)
    assert(intercept[IllegalArgumentException] { buffer.accept() }.getMessage.contains("4096"))
  }

  test("all unsigned tag bits are usable and exhaustion never wraps") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(0, () => Seq(capture), 0, 7, initialTag = 0xfffffffeL)
    for(tag <- Seq(-2, -1)) {
      assert(buffer.accept() == tag)
      buffer.complete(tag, 0)
      buffer.beforeCommit(tag)
      buffer.afterCommit(tag, 0)
    }
    intercept[IllegalArgumentException] { buffer.accept() }
  }

  test("overlap drains only through the latest touched memory report and honors byte enables") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(0, () => Seq(capture), 1000, 8, memoryDelay = 1000, firstMemoryHold = 1000)
    val first = buffer.accept(memory = true)
    val id = buffer.allocateStoreId()
    val bytes = Array[Byte](7, 8)
    val mask = Array[Byte](1)
    buffer.store(first, id, 100, bytes, mask)
    bytes(0) = 99; mask(0) = 0
    buffer.completeMemory(first)
    buffer.beforeCommit(first)
    buffer.afterCommit(first, 0)
    val second = buffer.accept(memory = true)
    buffer.load(second, 200, Array[Byte](9))
    buffer.completeMemory(second)
    buffer.beforeCommit(second)
    buffer.afterCommit(second, 0)
    buffer.beforeScalar(101, 1)
    assert(buffer.completed == 0)
    buffer.beforeScalar(100, 1)
    assert(buffer.completed == 1 && buffer.nonEmpty)
    assert(capture.events.contains(s"store $first $id 100 2 7 1"))
    buffer.broadcast(first, id)
    assert(capture.events.last == s"broadcast $first $id")
    buffer.beforeScalar(200, 1)
    assert(!buffer.nonEmpty)
  }

  test("observer drain leaves younger uncommitted accepts and later reports get a fresh delay") {
    val buffer = new VectorTraceBuffer(0, () => Nil, 0, 9, firstMemoryHold = 10000)
    val tag = buffer.accept(memory = true)
    buffer.load(tag, 0, Array[Byte](0))
    buffer.completeMemory(tag)
    buffer.beforeCommit(tag)
    buffer.afterCommit(tag, 0)
    val younger = buffer.accept()
    buffer.complete(younger, 0)
    buffer.drain(committedOnly = true)
    assert(buffer.completed == 1 && buffer.nonEmpty)
    buffer.beforeCommit(younger)
    buffer.afterCommit(younger, 1)
    assert(!buffer.nonEmpty)
  }

  test("a reversed WAW is caught before FIFO reporting can hide it") {
    val buffer = new VectorTraceBuffer(0, () => Nil, 0, 10)
    val older = buffer.accept(memory = true)
    val younger = buffer.accept()
    buffer.write(younger, 3, Array[Byte](1), Array[Byte](42))
    assert(intercept[IllegalArgumentException] {
      buffer.write(older, 3, Array[Byte](1), Array[Byte](7))
    }.getMessage.contains("REORDERED WRITE OVERLAP"))
  }

  test("store broadcasts before commit wait with their access and precede completion") {
    val capture = new Capture
    val buffer = new VectorTraceBuffer(0, () => Seq(capture), 0, 11)
    val tag = buffer.accept(memory = true)
    val id = buffer.allocateStoreId()
    buffer.store(tag, id, 100, Array[Byte](7), Array[Byte](1))
    buffer.broadcast(tag, id)
    buffer.completeMemory(tag)
    buffer.tick(100)
    assert(capture.events.isEmpty)
    buffer.beforeCommit(tag)
    capture.events += "commit"
    buffer.afterCommit(tag, 100)
    assert(capture.events.toList == List("memdefer 0 0", "commit", "store 0 0 100 1 7 1", "broadcast 0 0", "memcomplete 0 0"))
  }

  test("memory fault controls corrupt the intended report boundary") {
    for(fault <- Seq("mem-missing", "mem-late", "mem-scalar", "mem-reorder")) {
      val capture = new Capture
      val buffer = new VectorTraceBuffer(0, () => Seq(capture), 0, 12, fault, firstMemoryHold = 1000)
      val memory = buffer.accept(memory = true)
      buffer.load(memory, 100, Array[Byte](7))
      buffer.completeMemory(memory)
      buffer.beforeCommit(memory)
      buffer.afterCommit(memory, 0)
      val younger = buffer.accept()
      buffer.complete(younger, 0)
      buffer.beforeCommit(younger)
      buffer.afterCommit(younger, 1)
      if(fault == "mem-scalar") {
        buffer.beforeScalar(100, 1)
        buffer.beforeScalar(100, 1)
        assert(buffer.completed == 0)
      }
      buffer.drain()
      fault match {
        case "mem-missing" => assert(!capture.events.exists(_.startsWith("load")) && buffer.completed == 2)
        case "mem-late" =>
          buffer.tick(2000)
          buffer.drain()
          assert(!capture.events.exists(_.contains("complete")))
        case "mem-reorder" => assert(capture.events.filter(_.contains("complete")).head == "complete 0 1 0")
        case "mem-scalar" => assert(buffer.completed == 2)
      }
    }
  }

  test("an unannounced reservation may be cancelled without reusing its tag") {
    val buffer = new VectorTraceBuffer(0, () => Nil, 0, 13)
    val tag = buffer.accept(memory = true)
    buffer.cancelUnannounced(tag)
    assert(!buffer.nonEmpty && buffer.cancelled == 1 && buffer.accept() == tag + 1)
  }

  test("unit-stride classification includes masks whole registers and fault-only-first") {
    def mem(op: Int, mop: Int = 0, lumop: Int = 0, nf: Int = 0) =
      op.toLong | (6L << 12) | (lumop.toLong << 20) | (mop.toLong << 26) | (nf.toLong << 29)
    for(op <- Seq(7, 39)) {
      assert(VectorTraceBuffer.unitStride(mem(op)))
      assert(VectorTraceBuffer.unitStride(mem(op, lumop = 11)))
      for(nf <- Seq(0, 1, 3, 7)) assert(VectorTraceBuffer.unitStride(mem(op, lumop = 8, nf = nf)))
      for(mop <- 1 to 3) assert(!VectorTraceBuffer.unitStride(mem(op, mop = mop)))
      assert(!VectorTraceBuffer.unitStride(mem(op, nf = 1)))
    }
    assert(VectorTraceBuffer.unitStride(mem(7, lumop = 16)))
    assert(!VectorTraceBuffer.unitStride(mem(39, lumop = 16)))
    assert(VectorTraceBuffer.memoryObserver(0x0000000f, false))
    assert(VectorTraceBuffer.memoryObserver(0x0000202f, false))
    assert(VectorTraceBuffer.memoryObserver(0x12000073, false))
    assert(VectorTraceBuffer.memoryObserver(0x30002073, true))
    assert(!VectorTraceBuffer.memoryObserver(0x30002073, false))
  }

  test("integer scalar-result instructions are observers even when rd is x0") {
    def op(f6: Int, vs1: Int, f3: Int, vd: Int = 0) = (f6.toLong << 26) | (vs1.toLong << 15) | (f3 << 12) | (vd << 7) | 0x57L
    for(vs1 <- Seq(0, 16, 17); rd <- Seq(0, 5)) assert(!VectorTraceBuffer.queued(op(16, vs1, 2, rd)))
    assert(VectorTraceBuffer.queued(op(16, 16, 6))) // vmv.s.x
    assert(VectorTraceBuffer.queued(op(20, 16, 2))) // viota.m
    assert(VectorTraceBuffer.queued(op(0, 0, 0))) // vadd.vv
    assert(!VectorTraceBuffer.queued(op(0, 0, 7))) // vsetvli
    assert(VectorTraceBuffer.csrObserver(9, false))
    assert(VectorTraceBuffer.csrObserver(15, true))
    assert(!VectorTraceBuffer.csrObserver(0x300, false))
    assert(VectorTraceBuffer.csrObserver(0x100, true))
    assert(!VectorTraceBuffer.csrObserver(0x00A, true))
  }
}
