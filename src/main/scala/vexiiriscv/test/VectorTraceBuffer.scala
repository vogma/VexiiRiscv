package vexiiriscv.test

import rvls.spinal.TraceBackend

import scala.collection.mutable
import scala.util.Random

/** Keeps tagged effects behind their owning commit and reports completions in order. */
class VectorTraceBuffer(hartId: Int, backends: () => Seq[TraceBackend], maxDelay: Int, seed: Long,
                        fault: String = "", memoryDelay: Int = 0, firstMemoryHold: Int = 0,
                        initialTag: Long = 0L, memoryPastArithmetic: Boolean = false) {
  require(Seq(maxDelay, memoryDelay, firstMemoryHold).forall(v => v >= 0 && v < Int.MaxValue))
  require(initialTag >= 0 && initialTag <= 0xffffffffL)
  require(VectorTraceBuffer.faults.contains(fault))
  private class Entry(val tag: Int, val memory: Boolean) {
    val writes = mutable.ArrayBuffer[(Int, Array[Byte], Array[Byte])]()
    val effects = mutable.ArrayBuffer[(Boolean, TraceBackend => Unit)]()
    val footprint = mutable.HashSet[Long]()
    var announced, committed, done = false
    var saturation = 0
    var due = Long.MaxValue
  }
  private val pending = mutable.LinkedHashMap[Int, Entry]()
  private val random = new Random(seed)
  private var nextTag = initialTag
  private var nextStoreId = 0L
  private var firstMemory = true
  private var faultUsed = false
  private var holdAfterLateFault = false
  var accepted, completed, cancelled, writesBeforeCommit, completionsBeforeCommit = 0L
  var maxLive = 0

  def nonEmpty: Boolean = pending.nonEmpty
  def memoryNonEmpty: Boolean = pending.values.exists(_.memory)

  def accept(memory: Boolean = false): Int = {
    require(pending.size < VectorTraceBuffer.pendingCap, "vector trace pending-report cap exceeded (4096)")
    require(nextTag <= 0xffffffffL, "vector trace 32-bit tag sequence exhausted")
    val tag = nextTag.toInt
    nextTag += 1
    require(!pending.contains(tag), s"vector trace tag $tag reused while live")
    pending(tag) = new Entry(tag, memory)
    accepted += 1
    maxLive = math.max(maxLive, pending.size)
    tag
  }

  def cancelUnannounced(tag: Int): Unit = {
    require(!pending(tag).announced, "cannot cancel an announced vector trace tag")
    pending.remove(tag)
    cancelled += 1
  }

  def allocateStoreId(): Int = {
    require(nextStoreId <= 0xffffffffL, "vector trace store ID sequence exhausted")
    val id = nextStoreId.toInt
    nextStoreId += 1
    id
  }

  def write(tag: Int, reg: Int, mask: Array[Byte], data: Array[Byte]): Unit = {
    val entry = pending(tag)
    require(!entry.done, s"vector trace write after completion of tag $tag")
    // Check execution order before FIFO reporting could hide a reversed WAW.
    for(younger <- pending.values.dropWhile(_ ne entry).drop(1); (r, m, _) <- younger.writes if r == reg)
      require(!mask.indices.exists(i => (mask(i) & m(i)) != 0), "REORDERED WRITE OVERLAP")
    if(!entry.committed) writesBeforeCommit += 1
    entry.writes += ((reg, mask.clone(), data.clone()))
  }

  def load(tag: Int, address: Long, data: Array[Byte]): Unit = {
    val entry = pending(tag)
    require(entry.memory && !entry.done)
    val bytes = data.clone()
    entry.footprint ++= bytes.indices.map(address + _)
    entry.effects += ((true, b => b.loadDeferred(hartId, tag, address, bytes.length, bytes.clone())))
  }

  def store(tag: Int, id: Int, address: Long, data: Array[Byte], mask: Array[Byte]): Unit = {
    val entry = pending(tag)
    require(entry.memory && !entry.done)
    val bytes = data.clone()
    val enabled = mask.clone()
    entry.footprint ++= bytes.indices.filter(i => (enabled(i / 8) >> (i % 8) & 1) != 0).map(address + _)
    entry.effects += ((true, b => b.storeDeferred(hartId, tag, id, address, bytes.length, bytes.clone(), enabled.clone())))
  }

  def broadcast(tag: Int, id: Int): Unit = {
    val emit: TraceBackend => Unit = _.broadcastDeferred(hartId, tag, id)
    pending.get(tag) match {
      case Some(entry) => require(entry.memory); entry.effects += ((false, emit))
      case None => backends().foreach(emit) // Store-buffer broadcasts may outlive completion.
    }
  }

  private def finishEntry(tag: Int, memory: Boolean, vxsat: Int): Unit = {
    val entry = pending(tag)
    require(entry.memory == memory && !entry.done, s"duplicate or wrong-kind vector trace completion of tag $tag")
    require(vxsat == 0 || vxsat == 1)
    if(!entry.committed) completionsBeforeCommit += 1
    entry.saturation = vxsat
    entry.done = true
  }
  def complete(tag: Int, vxsat: Int): Unit = finishEntry(tag, memory = false, vxsat = vxsat)
  def completeMemory(tag: Int): Unit = finishEntry(tag, memory = true, vxsat = 0)

  def beforeCommit(tag: Int): Unit = {
    val entry = pending(tag)
    require(!entry.announced, s"duplicate vector trace commit of tag $tag")
    require(pending.values.takeWhile(_ ne entry).forall(_.announced), "vector trace announcement out of order")
    if(fault == "before-defer" && !faultUsed && entry.writes.nonEmpty) {
      val (reg, mask, data) = entry.writes.head
      faultUsed = true
      backends().foreach(_.writeVrfDeferred(hartId, tag, reg, mask.clone(), data.clone()))
    }
    if(entry.memory) backends().foreach(_.deferVectorMemory(hartId, tag))
    else backends().foreach(_.deferVector(hartId, tag))
    entry.announced = true
  }

  def afterCommit(tag: Int, cycle: Long): Unit = {
    val entry = pending(tag)
    require(entry.announced && !entry.committed)
    entry.committed = true
    val delay = if(entry.memory && firstMemory && firstMemoryHold != 0) firstMemoryHold
                else random.nextInt((if(entry.memory) memoryDelay else maxDelay) + 1)
    if(entry.memory) firstMemory = false
    val olderDue = pending.values.takeWhile(_ ne entry).filter(_.committed).lastOption.map(_.due).getOrElse(cycle)
    entry.due = math.max(cycle + delay, olderDue)
    tick(cycle)
  }

  private def ready(entry: Entry): Boolean = entry.committed && entry.done
  // A memory tag is deferred only behind finished reports, so it can always be released in order.
  def committedDone: Boolean = pending.values.forall(e => !e.committed || e.done)
  private def emit(entry: Entry): Unit = {
    val tag = entry.tag
    require(ready(entry), s"vector trace tag $tag has not committed and completed (${if(entry.memory) "memory" else "arithmetic"}, committed=${entry.committed}, done=${entry.done})")
    for((access, effect) <- entry.effects) {
      if(access && fault == "mem-missing" && !faultUsed) faultUsed = true
      else backends().foreach(effect)
    }
    val corruptWrite = !faultUsed && entry.writes.nonEmpty && (fault == "missing" || fault == "wrong-tag")
    if(corruptWrite) faultUsed = true
    if(!corruptWrite || fault != "missing") for((reg, mask, data) <- entry.writes) {
      val reportedTag = if(corruptWrite) tag ^ Int.MinValue else tag
      backends().foreach(_.writeVrfDeferred(hartId, reportedTag, reg, mask.clone(), data.clone()))
    }
    if(entry.memory) backends().foreach(_.completeVectorMemory(hartId, tag))
    else backends().foreach(_.completeVector(hartId, tag, entry.saturation))
    if(fault == "duplicate" && !faultUsed) {
      faultUsed = true
      backends().foreach(_.completeVector(hartId, tag, entry.saturation))
    }
    pending.remove(tag)
    completed += 1
  }

  private def emitHead(): Unit = {
    if(fault == "mem-reorder" && !faultUsed && pending.head._2.memory && pending.size > 1) {
      val younger = pending.values.drop(1).head
      if(ready(younger)) { faultUsed = true; emit(younger) }
    }
    emit(pending.head._2)
  }
  private def headReady: Boolean = pending.headOption.exists { case (_, e) => ready(e) }
  // A completed memory tag may leave past older running arithmetic; the checker requires disjoint destinations.
  private def emitMemory(): Unit = {
    val next = pending.values.dropWhile(e => !e.memory && e.committed && !e.done).headOption
    if(memoryPastArithmetic && !headReady && next.exists(e => e.memory && ready(e))) emit(next.get) else emitHead()
  }

  def tick(cycle: Long): Unit = {
    while(!holdAfterLateFault && headReady && pending.head._2.due <= cycle) emitHead()
  }

  def flushReadyPrefix(): Unit = {
    while(!holdAfterLateFault && headReady) emitHead()
  }

  // Only a committed prefix can precede a retiring observer; later accepts stay pending.
  def drain(committedOnly: Boolean = false, memoryOnly: Boolean = false): Unit = {
    if(holdAfterLateFault) return
    while(pending.nonEmpty && (!committedOnly || pending.head._2.committed) && (!memoryOnly || pending.values.exists(_.memory))) {
      val entry = pending.head._2
      if(!faultUsed && (fault == "late" || fault == "mem-late" && entry.memory)) {
        require(ready(entry))
        faultUsed = true
        holdAfterLateFault = true
        pending.remove(entry.tag) // Leave the checker tag live across the observer.
        return
      } else if(memoryOnly) emitMemory() else emitHead()
    }
  }

  def beforeScalar(address: Long, length: Int): Unit = {
    if(holdAfterLateFault) return
    val overlap = pending.values.filter(e => e.memory && (0 until length).exists(i => e.footprint(address + i))).lastOption
    if(overlap.nonEmpty && fault == "mem-scalar") faultUsed = true
    else overlap.foreach { last => while(pending.contains(last.tag)) emitMemory() }
  }

  def stats: String = s"accepted=$accepted completed=$completed cancelled=$cancelled maxLive=$maxLive earlyWrites=$writesBeforeCommit earlyCompletions=$completionsBeforeCommit"
}

object VectorTraceBuffer {
  val pendingCap = 4096
  val faults = Set("", "missing", "duplicate", "wrong-tag", "late", "before-defer",
                   "mem-missing", "mem-late", "mem-scalar", "mem-reorder")
  def queued(instruction: Long): Boolean = {
    val funct3 = (instruction >>> 12) & 7
    val scalarResult = (instruction >>> 26 & 63) == 16 && funct3 == 2 && Set(0L, 16L, 17L).contains(instruction >>> 15 & 31)
    (instruction & 127) == 0x57 && funct3 != 7 && !scalarResult
  }

  def unitStride(instruction: Long): Boolean = {
    val op = instruction & 127
    val width = instruction >>> 12 & 7
    val lumop = instruction >>> 20 & 31
    val nf = instruction >>> 29 & 7
    (op == 7 || op == 39) && (width == 0 || width >= 5) && (instruction >>> 26 & 7) == 0 &&
      ((nf == 0 && (lumop == 0 || lumop == 11 || op == 7 && lumop == 16)) ||
        lumop == 8 && Set(0L, 1L, 3L, 7L).contains(nf))
  }

  def memoryObserver(instruction: Long, csrWrite: Boolean): Boolean = {
    val op = instruction & 127
    op == 0x0f || op == 0x2f || csrWrite || op == 0x73 && (instruction >>> 12 & 7) == 0
  }

  def csrObserver(address: Int, writes: Boolean): Boolean =
    address == 0x009 || address == 0x00F || writes && (address == 0x300 || address == 0x100)
}
