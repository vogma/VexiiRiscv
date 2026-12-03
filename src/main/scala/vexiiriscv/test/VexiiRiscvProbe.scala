package vexiiriscv.test

import rvls.spinal.{TraceBackend, TraceIo}
import spinal.core._
import spinal.core.sim._
import spinal.lib.bus.misc.SizeMapping
import spinal.lib.misc.database.Element
import vexiiriscv.Global.PC_WIDTH
import vexiiriscv._
import vexiiriscv.decode.Decode
import vexiiriscv.execute.lsu._
import vexiiriscv.execute.vector.{VectorLsuService, VectorPlugin}
import vexiiriscv.fetch.FetchPipelinePlugin
import vexiiriscv.memory.{MmuPlugin, PmpPlugin, PmpService}
import vexiiriscv.misc.{PerformanceCounterPlugin, PrivilegedPlugin}
import vexiiriscv.riscv.FloatRegFile
//import vexiiriscv.execute.LsuCachelessPlugin
import vexiiriscv.fetch.Fetch
import vexiiriscv.riscv.{IntRegFile, Riscv, RiscvPlugin}
import vexiiriscv.test.konata.{Comment, End, Flush, Retire, Spawn, Stage}

import scala.collection.mutable
import scala.collection.mutable.ArrayBuffer

object VexiiRiscvProbe {
  def amoWriteValue(operation: Int, bytes: Int, operand: Long, oldMemoryValue: Long): Long = {
    import LsuCachelessBusAmo._

    val bits = bytes match {
      case 1 | 2 | 4 | 8 => bytes * 8
      case _ => throw new IllegalArgumentException(s"Unsupported AMO width $bytes")
    }
    val mask = if(bits == 64) -1L else (1L << bits) - 1
    def truncated(value: Long) = value & mask
    def signed(value: Long) = if(bits == 64) value else truncated(value) << (64 - bits) >> (64 - bits)

    val rf = truncated(operand)
    val mem = truncated(oldMemoryValue)
    val result = operation match {
      case AMOSWAP => rf
      case AMOADD  => rf + mem
      case AMOXOR  => rf ^ mem
      case AMOAND  => rf & mem
      case AMOOR   => rf | mem
      case AMOMIN  => if(signed(rf) < signed(mem)) rf else mem
      case AMOMAX  => if(signed(rf) > signed(mem)) rf else mem
      case AMOMINU => if(java.lang.Long.compareUnsigned(rf, mem) < 0) rf else mem
      case AMOMAXU => if(java.lang.Long.compareUnsigned(rf, mem) > 0) rf else mem
      case _ => throw new IllegalArgumentException(f"Unsupported AMO operation 0x$operation%X")
    }
    truncated(result)
  }
}

/**
 * VexiiRiscvProbe can be used in a simulation to probe the activities of VexiiRiscv
 * and notifies a list of TraceBackend with what happened (ex commit, memory load, memory store, trap, ...)
 *
 * There is a few useful backends :
 * - RVLS to check that the simulated VexiiRiscv CPU is doing things right
 * - A file backend, to keep a text file trace of what happened (instead of having to look into a waveform)
 *
 * It also keep a trace of various performance metrics, as the IPC, branch miss rate, ...
 */
class VexiiRiscvProbe(cpu : VexiiRiscv, kb : Option[konata.Backend], var withRvls : Boolean = true,
                     vectorReportSignals: Option[VectorReportSignals] = None) {
  var enabled = true
  var trace = true
  var checkLiveness = true
  var livenessThreshold = 32000l
  var vectorDeferReports = -1
  val vectorEngine = cpu.host.get[VectorPlugin].exists(_.memoryDecoupled)
  // Load data has its own VRF write port: the unit port then never carries a load
  val vectorLoadWritePort = cpu.host.get[VectorPlugin].exists(_.loadWritePort)
  var vectorDeferMemory = -1
  var vectorDeferHold = 0
  var vectorDeferEarly = false
  var vectorDeferFault = ""
  // A vector arithmetic queue in the RTL: its accepted instructions report their effects by tag after the commit
  val vectorQueue = cpu.host.get[VectorPlugin].exists(_.queueDepth > 0)
  lazy val vectorTagCount = cpu.host[VectorPlugin].logic.e0.queue.q.tagCount
  // Unfenced vector uops may set VS Dirty while older uops are in flight: report it with the owning uop's commit
  val vectorVsAtCommit = cpu.host.get[VectorPlugin].exists(_.noFence)
  // Vector memory may run behind older accepted instructions: only their committed, completed prefix is reported first
  val vectorMemoryOverlap = cpu.host.get[VectorPlugin].exists(_.memoryOverlap)
  // vcpop.m, vfirst.m and vmv.x.s may commit behind older accepted instructions that write none of their sources
  val vectorScalarSources = cpu.host.get[VectorPlugin].exists(_.scalarSources)
  def isVectorScalarResult(i: Long): Boolean = (i & 0xFC00707FL) == 0x40002057L && Set(0, 16, 17).contains(((i >> 15) & 0x1F).toInt)
  def withVectorMemoryDeferral = vectorEngine || vectorDeferMemory >= 0
  def withVectorDeferral = vectorDeferReports >= 0 || withVectorMemoryDeferral || vectorDeferEarly || vectorQueue || vectorEngine
  def vectorIdle = vwb.forall(v => (v.queueIdle == null || v.queueIdle.toBoolean) &&
    (v.engineTaps == null || !v.engineTaps.busy.toBoolean))
  // Cycles in which each queue coverage event of the RTL was seen
  val vectorQueueEventNames = List("full", "acceptPop", "acceptComplete", "otherFreeze", "csrHold", "trapHold", "debugHold", "xretHold")
  val vectorQueueEvents = Array.fill(vectorQueueEventNames.size)(0L)
  var backends = ArrayBuffer[TraceBackend]()
  val commitsCallbacks = ArrayBuffer[(Int, Long) => Unit]()
  val autoStoreBroadcast = cpu.host.get[LsuCachelessPlugin].nonEmpty
  val nativeCacheless = cpu.host.get[LsuCachelessPlugin].exists(p => !p.getLsuCachelessBus().cmd.valid.isDirectionLess)

  val hartsIds = cpu.host.get[PrivilegedPlugin].get.hartIds

  def get[T](e : Element[T]) = cpu.database(e)
  val xlen = get(Riscv.XLEN)
  val flen = get(Riscv.FLEN)
  val hartsCount = get(Global.HART_COUNT)
  val fetchIdWidth = get(Fetch.ID_WIDTH)
  val decodeIdWidth = get(Decode.DOP_ID_WIDTH)
  val microOpIdWidth = get(Decode.UOP_ID_WIDTH)
  val microOpIdMask = (1 << microOpIdWidth)-1
  val withFetch = true

  val disass = try {
    if(!withRvls) 0 else rvls.jni.Frontend.newDisassemble(xlen)
  } catch {
    case e : Throwable => withRvls = false; 0
  }

  val harts = hartsIds.map(new HartCtx(_)).toArray
  val wbp = cpu.host[WhiteboxerPlugin].logic.get
  val vwb = cpu.host.get[VectorPlugin].map(_.logic.whitebox)
  val vectorMemoryEnabled = cpu.host.get[VectorPlugin].exists(_.withMemory)
  val vectorBytes = cpu.host.get[VectorPlugin].map(_.regFile.vrf.p.vlen / 8).getOrElse(0)
  val vectorBeatBytes = cpu.host.get[VectorPlugin].map(_.dlen / 8).getOrElse(0)
  val vectorShadow = Array.fill(32, vectorBytes)(0.toByte)
  val vectorAccessMax = vectorBytes * 8 // LMUL=8, EEW=8
  val scalarStoreIds = 1 << Decode.STORE_ID_WIDTH
  // Vector IDs stay owned until the architectural boundary, after the hardware slot can be reused.
  val vectorStoreIdEnd = scalarStoreIds + (if(vectorAccessMax != 0) vectorAccessMax + scalarStoreIds else 0)
  val vectorCsrs = Set(0x008, 0x009, 0x00A, 0x00F)

  // OP-V (including vset*), or a vector load/store (LOAD-FP/STORE-FP with a vector width)
  def isVectorInstruction(instruction : Long) : Boolean = {
    val opcode = instruction & 0x7F
    val width = (instruction >> 12) & 7
    opcode == 0x57 || (opcode == 0x07 || opcode == 0x27) && (width == 0 || width >= 5)
  }
  def isVectorMemory(instruction : Long) = vectorMemoryEnabled && isVectorInstruction(instruction) && (instruction & 0x7F) != 0x57

  val proxies = new wbp.Proxies(){
    override def interrupt(hartId: Int, intId: Int, value: Boolean): Unit = {
      backends.foreach(_.setInterrupt(hartsIds(hartId), intId, value))
    }
  }

  def add(tracer: TraceBackend): this.type = {
    backends += tracer
    harts.foreach(_.add(tracer))
    proxies.interrupts.sync()
    this
  }

  def addHead(tracer: TraceBackend): this.type = {
    backends.insert(0, tracer)
    harts.foreach(_.add(tracer))
    proxies.interrupts.sync()
    this
  }

  // Figure out the PMA (Physical Memory Attributes) from the plugins themselves and notify the backends.
  def autoRegions(): Unit = {
    cpu.host.services.foreach {
      case p: LsuCachelessPlugin => p.regions.foreach { region =>
        backends.foreach { b =>
          region.mapping match {
            case SizeMapping(base, size) => for(hartId <- hartsIds) b.addRegion(hartId, region.isIo.toInt, base.toLong, size.toLong)
          }
        }
      }
      case p: LsuPlugin => p.ioRegions.foreach { region =>
        backends.foreach { b =>
          region.mapping match {
            case SizeMapping(base, size) => for(hartId <- hartsIds) b.addRegion(hartId, region.isIo.toInt, base.toLong, size.toLong)
          }
        }
      }
      case p: LsuL1Plugin => p.regions.foreach { region =>
        backends.foreach { b =>
          region.mapping match {
            case SizeMapping(base, size) => for(hartId <- hartsIds) b.addRegion(hartId, region.isIo.toInt, base.toLong, size.toLong)
          }
        }
      }
      case p =>
    }
  }

  def flush(): Unit = {

  }

  def close(): Unit = {
    harts.foreach(_.close())
    if(withRvls) rvls.jni.Frontend.deleteDisassemble(disass)
  }

  def finish(): Unit = {
    require(harts.forall(_.vectorRecord == null), "unfinished vector instruction at end of run")
    if(withVectorDeferral) harts.foreach { hart =>
      hart.vectorReports.drain()
      println(s"Vector reports hart ${hart.hartId}: ${hart.vectorReports.stats}")
    }
    if(vectorEngine) harts.foreach { hart =>
      require(hart.vectorEngineTags.forall(_.isEmpty), "unfinished vector engine slot at end of run")
      println(s"Vector engine hart ${hart.hartId}: commits=${hart.vectorEngineCommits} accesses=${hart.vectorEngineAccesses} writes=${hart.vectorEngineWrites} done=${hart.vectorEngineDone}")
    }
    if(vectorQueue) println("Vector queue events: " + vectorQueueEventNames.zip(vectorQueueEvents).map { case (n, c) => s"$n=$c" }.mkString(" "))
    backends.foreach(_.finish())
  }

  def clearStats(): Unit = {
    for (hart <- harts) {
      hart.jbStats.clear()
      hart.branchStats.clear()
      hart.commits = 0
    }
    statsCycleOffset = cycle
  }

  var statsCycleOffset = 0l
  def getStats(): String = {
    val str = new StringBuilder()
    str ++= "### Stats ###\n"
    for (hart <- harts) {
      val stats = hart.jbStats.toArray.sortBy(_._2.failed)
      val total = new JbStats()
      for ((pc, data) <- stats) {
        total.count += data.count
        total.failed += data.failed
        total.taken += data.taken
      }
//      for ((pc, data) <- stats) {
//        str ++= f"- 0x${pc}%08X : ${data.toString()}\n"
//      }
      str ++= f"kind :  miss / times     miss  taken\n"
      str ++= f"J/B  : ${total.toString()}\n"
      str ++= f"  B  : ${hart.branchStats.toString()}\n"
    }

    def cycleRatio(times: Long) = {
      val rate = (1000f * times / (cycle-statsCycleOffset)).toInt
      f"${times}%7d / ${cycle-statsCycleOffset}%7d ${rate / 10}%3d.${rate % 10}%%"
    }

    for ((hw, i) <- wbp.perf.dispatchFeedCounters.zipWithIndex) {
      str ++= f"Dispatch  $i   : ${cycleRatio(hw.toLong)}\n"
    }
    for ((hw, i) <- wbp.perf.candidatesCountCounters.zipWithIndex) {
      str ++= f"Candidate $i   : ${cycleRatio(hw.toLong)}\n"
    }
    str ++= f"Dispatch halt : ${cycleRatio(wbp.perf.dispatchHazardsCounter.toLong)}\n"
    str ++= f"Execute  halt : ${cycleRatio(wbp.perf.executeFreezedCounter.toLong)}\n"
    str ++= f"IPC           : ${cycleRatio(harts.map(_.commits).sum)}\n"
    str.toString()
  }

  onSimEnd(close())

  def pcExtends(pc: Long) = if (xlen == 32) (pc << 32) >> 32 else pc
  def xlenExtends(value: Long) = if (xlen == 32) (value << 32) >> 32 else value

  class JbStats(){
    var count = 0l
    var failed = 0l
    var taken = 0l

    def clear(): Unit = {
      count = 0
      failed = 0
      taken = 0
    }

    override def toString(): String ={
      val rate = (1000f*failed/count).toInt
      val rate2 = (1000f*taken/count).toInt
      f"${failed}%5d / ${count}%5d ${rate/10}%3d.${rate%10}%% ${rate2/10}%3d.${rate2%10}%%"
    }
  }

  class HartCtx(val hartId : Int) {
    val fetch = Array.fill(1 << fetchIdWidth)(new FetchCtx())
    val decode = Array.fill(1 << decodeIdWidth)(new DecodeCtx())
    val microOp = Array.fill(1 << microOpIdWidth)(new MicroOpCtx())
    var lastUopId = -1l

    var microOpRetirePtr, microOpAllocPtr = 0
    var lastCommitAt = 0l

    var commits = 0l

    val pendingTraps = mutable.Queue[(Boolean, Int, Int, Long, Long)]()
    var vs = 0 // mstatus.VS reset value
    var vsDirtyPending = false // a uop that set VS Dirty has not retired yet
    var lastTrapInstruction = -1l
    var vectorRecord: VectorRecord = null
    val vectorStores = mutable.Map[Int, VectorAccess]()
    val liveVectorStoreIds = mutable.Set[Int]()
    lazy val vectorReports = new VectorTraceBuffer(hartId, () => backends.toVector, math.max(0, vectorDeferReports), 0x564543L + hartId, vectorDeferFault, math.max(0, vectorDeferMemory), vectorDeferHold, memoryPastArithmetic = vectorEngine)

    // The trace tag of each RTL queue tag, set when the RTL accepts the instruction
    val vectorRtlTags = Array.fill[Option[Int]](8)(None)
    val vectorEngineTags = Array.fill[Option[Int]](4)(None)
    var vectorEngineCommits, vectorEngineAccesses, vectorEngineWrites, vectorEngineDone = 0L
    var vectorQueueAccepts = 0L

    def vectorTag(uop: MicroOpCtx): Int = {
      if(uop.vectorTag.isEmpty) uop.vectorTag = Some(vectorReports.accept())
      uop.vectorTag.get
    }

    def openVector(uop: MicroOpCtx): VectorRecord = {
      if(vectorRecord == null) {
        val candidate = withVectorMemoryDeferral && VectorTraceBuffer.unitStride(uop.instruction)
        if(withVectorDeferral && !candidate) {
          if(vectorMemoryOverlap) vectorReports.flushReadyPrefix() else vectorReports.drain(committedOnly = true)
        }
        vectorRecord = new VectorRecord(uop, candidate)
      }
      require(vectorRecord.pc == uop.pc && vectorRecord.instruction == uop.instruction, "vector retry changed instruction identity")
      vectorRecord.uop = uop // A retry re-dispatches under a new micro-op; the latest attempt commits.
      vectorRecord
    }

    def vectorStoreBroadcast(id: Int): Boolean = vectorStores.remove(id) match {
      case Some(access) =>
        access.traceTag match {
          case Some(tag) => vectorReports.broadcast(tag, access.deferredId)
          case None =>
            if(access.owner != null && access.owner.accessHeld && !access.checked)
              access.owner.accessEvents += (b => b.storeBroadcast(hartId, access.id))
            else backends.foreach(_.storeBroadcast(hartId, access.id))
        }
        access.broadcast = true
        if(access.checked) liveVectorStoreIds -= access.id
        true
      case None => false
    }

    def flushVectorAccesses(): Unit = {
      val record = vectorRecord
      if(record != null && record.accessHeld) {
        vectorReports.drain(committedOnly = true, memoryOnly = vectorMemoryOverlap)
        record.candidate = false
        record.accessHeld = false
        record.traceTag.foreach(vectorReports.cancelUnannounced)
        record.traceTag = None
        for(event <- record.accessEvents) backends.foreach(event)
        record.accessEvents.clear()
      }
    }

    def beforeScalar(address: Long, length: Int): Unit = if(withVectorMemoryDeferral) {
      vectorReports.beforeScalar(address, length)
      if(vectorRecord != null && vectorRecord.candidate &&
        (vectorRecord.loads ++ vectorRecord.stores).exists(_.overlaps(address, length))) flushVectorAccesses()
    }

    def canDeferMemory(uop: MicroOpCtx): Boolean = withVectorMemoryDeferral && vectorRecord != null &&
      (vectorRecord.uop eq uop) && vectorRecord.candidate && uop.didCommit && vectorRecord.config.isEmpty && uop.ioAccesses.isEmpty &&
      (vectorRecord.loads.nonEmpty || vectorRecord.stores.nonEmpty) && (!vectorMemoryOverlap || vectorReports.committedDone)

    def emitVector(defer: Boolean = false): Option[Int] = {
      val record = vectorRecord
      require(record != null, "no open vector memory instruction")
      require(record.vstart.nonEmpty, "vector memory boundary has no final vstart")
      val tag = if(defer) {
        if(record.traceTag.isEmpty) record.traceTag = Some(vectorReports.accept(memory = true))
        record.traceTag
      } else None
      if(defer) {
        for(access <- record.loads) vectorReports.load(tag.get, access.address, access.data)
        for(access <- record.stores) {
          access.traceTag = tag
          access.deferredId = vectorReports.allocateStoreId()
          vectorReports.store(tag.get, access.deferredId, access.address, access.data, access.mask)
          if(access.broadcast) vectorReports.broadcast(tag.get, access.deferredId)
        }
        for((reg, mask, data) <- record.writes) vectorReports.write(tag.get, reg, mask, data)
        vectorReports.completeMemory(tag.get)
      } else {
        if(withVectorMemoryDeferral) {
          if(vectorMemoryOverlap) { vectorReports.flushReadyPrefix(); vectorReports.drain(committedOnly = true, memoryOnly = true) }
          else vectorReports.drain(committedOnly = true)
          flushVectorAccesses()
        } else if(withVectorDeferral && vectorMemoryOverlap) vectorReports.flushReadyPrefix()
        for((reg, mask, data) <- record.writes) backends.foreach(_.writeVrf(hartId, reg, mask, data))
      }
      record.vstart.foreach(value => backends.foreach(_.writeRf(hartId, 5, 0x008, BigInt(value).toBytes(64))))
      for((vl, vtype) <- record.config) {
        backends.foreach(_.writeRf(hartId, 5, 0xC20, BigInt(vl).toBytes(64)))
        backends.foreach(_.writeRf(hartId, 5, 0xC21, BigInt(vtype).toBytes(64)))
      }
      for(access <- record.stores) {
        access.checked = true
        access.owner = null
        if(access.broadcast) liveVectorStoreIds -= access.id
      }
      vectorRecord = null
      tag
    }

    val jbStats = mutable.HashMap[Long, JbStats]()
    val branchStats = new JbStats()

    val konataThread = kb.map(_.newThread())

    def add(tracer: TraceBackend): Unit = {
      for (hartId <- hartsIds) {
        val csrp = cpu.host.get[PrivilegedPlugin] match {
          case Some(x) => "M" + x.p.withSupervisor.mux("S", "") + x.p.withUser.mux("U", "")
          case None => "M"
        }
        val riscvPlugin = cpu.host[RiscvPlugin]
        val isa = s"RV${xlen}${ExtensionManager.getIsaStr(riscvPlugin.isa)}"
        tracer.newCpuMemoryView(hartId, 16 + vectorAccessMax, vectorStoreIdEnd)
        tracer.newCpu(
          hartId = hartId,
          isa = isa,
          priv = csrp,
          physWidth = get(Global.PHYSICAL_WIDTH),
          pmpNum = cpu.host.get[PmpService].map(_.getPmpNum).getOrElse(0),
          triggerCount = cpu.host.get[PrivilegedPlugin].map(_.p.debugTriggers).getOrElse(0),
          asidWidth = cpu.host.get[MmuPlugin].map(_.asidWidth).getOrElse(0),
          memoryViewId = hartId
        )
        // RV32 with 8-byte vector elements: IO elements take an access fault where Spike performs the access
        if (cpu.host.get[VectorLsuService].exists(s => s.withVector && s.vectorElen == 64) && get(Riscv.LSLEN) < 64) tracer.setPolicy(hartId, "ioWideFault=1")
        if (vectorMemoryOverlap || withVectorMemoryDeferral) tracer.setPolicy(hartId, "memoryBehindDeferred=1")
        if (vectorScalarSources) tracer.setPolicy(hartId, "scalarBehindDeferred=1")
        if (withVectorMemoryDeferral) tracer.setPolicy(hartId, "scalarBehindDeferredMemory=1")
        if (vectorEngine) tracer.setPolicy(hartId, "memoryPastDeferred=1")
        cpu.host.get[PmpPlugin].filter(p => p.p.pmpSize > 0 && p.p.granularity != 4096).foreach(p => tracer.setPolicy(hartId, s"pmpGranularity=${p.p.granularity}"))
        val pc = if(xlen == 32) 0x80000000l else 0x80000000l
        tracer.setPc(hartId, pc)
      }
    }

    def close(): Unit = {
      konataThread.foreach(_.cycleLock = Long.MaxValue)
    }
  }

  class FetchCtx() {
    val spawnAts = mutable.LinkedHashMap[Int, Long]()
  }

  class DecodeCtx() {
    var laneId = 0
    var fetchId = -1
    val spawnAts = mutable.LinkedHashMap[Int, Long]()
    var pc = 0l
  }


  // enabled: byte enables of the access, all bytes by default
  class VectorAccess(val id: Int, val address: Long, val data: Array[Byte], enabled: Long = -1) {
    val length = data.length
    val mask = Array.fill((length + 7) / 8)(0.toByte)
    for(i <- 0 until length if (enabled >> i & 1) != 0) mask(i / 8) = (mask(i / 8) | (1 << (i % 8))).toByte
    var broadcast, checked = false
    var owner: VectorRecord = null
    var traceTag = Option.empty[Int]
    var deferredId = 0
    def overlaps(base: Long, bytes: Int): Boolean = (0 until length).exists { i =>
      (mask(i / 8) >> (i % 8) & 1) != 0 && (0 until bytes).exists(j => address + i == base + j)
    }
  }

  class VectorRecord(var uop: MicroOpCtx, var candidate: Boolean) {
    val pc = uop.pc
    val instruction = uop.instruction
    var traceTag = Option.empty[Int]
    var accessHeld = withVectorMemoryDeferral
    val accessEvents = ArrayBuffer[TraceBackend => Unit]()
    val loads, stores = ArrayBuffer[VectorAccess]()
    val writes = ArrayBuffer[(Int, Array[Byte], Array[Byte])]()
    var vstart = Option.empty[Long]
    var config = Option.empty[(Long, Long)] // vl and vtype of a fault-only-first trim
  }

  class MicroOpCtx() {
    var pc = 0l
    var fetchId = -1
    var decodeId = -1
    var spawnAt = -1l
    var issueAt = -1l
    val executeAts = mutable.LinkedHashMap[Int, Long]()
    var executeLaneId = -1
    var completionAt = -1l
    var flushAt = -1l
    var retireAt = -1l
    var instruction = -1l

    def spawned = spawnAt != -1
    def done = !spawned || retireAt != -1 || flushAt != -1
    def didCommit = done && commit

    var trap, commit = false

    var integerWriteValid = false
    var integerWriteData = Array.empty[Byte]
    var floatWriteValid = false
    var floatWriteData = Array.empty[Byte]
    var floatFlags = -1

    var csrValid = false
    var csrWriteDone = false
    var csrReadDone = false
    var csrAddress = -1
    var csrWriteData = Array.empty[Byte]
    var csrReadData = Array.empty[Byte]

    var lsuAddress = -1l
    var lsuLen = 0
    var lsuAmo = false
    var storeValid = false
    var storeData = Array.empty[Byte]
    var storeSqId = -1
    var loadValid = false
    var loadLqId = 0
    var loadData = Array.empty[Byte]

    var isSc = false
    var scFailure = false

    var vectorValid = false
    var vectorTag = Option.empty[Int]
    var vectorMemoryTag = Option.empty[Int]
    var vectorDirty = false
    var vectorVxsat = 0
    val vectorCsrWrites = ArrayBuffer[(Int, Long)]() // Implicit vl, vtype, vstart updates
    val vectorWrites = ArrayBuffer[(Int, Array[Byte], Array[Byte])]()
    val ioAccesses = ArrayBuffer[TraceIo]() // Reported when this uop retires


    def traceT2s(cycle : Long) = cycle match {
      case 0l => ""
      case v => v.toString
    }
    def toKonata(hart : HartCtx): Unit = {
      if(!trace) return
      val fetch = hart.fetch(fetchId)
      val decode = hart.decode(decodeId)
      val instruction = if(withRvls) rvls.jni.Frontend.disassemble(disass, this.instruction) else "? rvls disabled ?"

      val i = new konata.Instruction()
      assert(fetch.spawnAts.contains(0))
      assert(decode.spawnAts.contains(0))
      val fetchSpawnAt = fetch.spawnAts(0)
      i += new Spawn(fetchSpawnAt, hart.hartId)

      val fetchs = fetch.spawnAts.toSeq.filter(_._2 <= decode.spawnAts(0)).sortBy { case (stageId, at) => (at, stageId) }
      assert(fetchs.nonEmpty)
      fetchs.foreach { case (stageId, at) =>
        i += new Stage(at, 0, s"F$stageId")
      }
      fetchs.lastOption.foreach { case (stageId, at) =>
        i += new End(decode.spawnAts(0), 0, s"F$stageId")
      }

      i += new Comment(decode.spawnAts(0), f"${decode.pc}%X : $instruction")
      val decodes = decode.spawnAts.toSeq.sortBy { case (stageId, at) => (at, stageId) }
      assert(decodes.nonEmpty)
      decodes.foreach { case (stageId, at) =>
        i += new Stage(at, decode.laneId, s"D${stageId}")
      }
      val endAt = if (didCommit) retireAt else flushAt max retireAt
      val executes = executeAts.toSeq.filter(_._2 <= endAt).sortBy { case (stageId, at) => (at, stageId) }
      decodes.lastOption.foreach { case (stageId, at) =>
        val stopAt = executes.headOption.map(_._2).getOrElse(endAt)
        i += new End(stopAt, decode.laneId, s"D${stageId}")
      }
      executes.foreach { case (stageId, at) =>
        i += new Stage(at, executeLaneId, s"E$stageId")
      }
      executes.lastOption.foreach { case (stageId, at) =>
        i += new End(endAt, executeLaneId, s"E$stageId")
      }
      if (didCommit) {
        i += new Retire(retireAt)
      } else {
        i += new Flush(flushAt max retireAt)
      }
      kb.foreach(_.insert(i))
    }

    def clear() {
      fetchId = -1
      decodeId = -1
      spawnAt = -1l
      issueAt = -1l
      executeAts.clear()
      executeLaneId = -1
      completionAt = -1l
      flushAt = -1l
      retireAt = -1l

      trap = false
      commit = false
      integerWriteValid = false;
      floatWriteValid = false;
      csrValid = false;
      csrWriteDone = false;
      csrReadDone = false;
      floatFlags = 0;
      loadValid = false
      storeValid = false
      isSc = false
      lsuAmo = false
      vectorValid = false
      vectorTag = None
      vectorMemoryTag = None
      vectorDirty = false
      vectorVxsat = 0
      vectorCsrWrites.clear()
      vectorWrites.clear()
      ioAccesses.clear()
    }

    clear()
  };

  val lsuClpb = cpu.host.get[LsuCachelessBusProvider].map(_.getLsuCachelessBus())
  val pendingLsu = lsuClpb.map(bus => Array.fill[ProbeTraceLsu](bus.p.pendingMax)(null))

  class ProbeTraceLsu extends TraceIo {
    var sizel2 = 0
    var io = false
    var fromHart = false
    var threadId = 0
    var hartId = 0
    var uopId = 0
    var amoEnable = false
    var amoOp = 0
  }


  def checkPipelines(): Unit = {
    import proxies._
    val queueEvents = ArrayBuffer[() => Unit]()
    def queueEvent(event: () => Unit): Unit = if(withVectorMemoryDeferral) queueEvents += event else event()

    for (fetch <- proxies.fetchs) if (fetch.fire.toBoolean) {
      val hart = harts(fetch.hartd.toInt)
      val fetchId = fetch.id.toInt
      val ctx = hart.fetch(fetchId)
      if (fetch.stageId == 0) ctx.spawnAts.clear()
      ctx.spawnAts(fetch.stageId) = cycle
    }

    for (decode <- decodes) if (decode.spawn.toBoolean) {
      val hart = harts(decode.hartId.toInt)
      val decodeId = decode.decodeId.toInt
      val ctx = hart.decode(decodeId)

      if (decode.stageId == 0) ctx.spawnAts.clear()

      val fetchId = decode.fetchId.toInt
      ctx.pc = decode.pc.toLong
      ctx.fetchId = fetchId
      ctx.laneId = decode.laneId
      ctx.spawnAts(decode.stageId) = cycle
    }

    for(serialized <- wbp.serializeds) if (serialized.fire.toBoolean) {
      val hart = harts(serialized.hartId.toInt)
      val decodeId = serialized.decodeId.toInt
      val microOpId = serialized.microOpId.toInt
      val ctx = hart.microOp(microOpId)
      val decodeCtx = hart.decode(decodeId)
      ctx.clear()
      ctx.fetchId = decodeCtx.fetchId
      ctx.decodeId = decodeId
      ctx.instruction = serialized.microOp.toLong
      ctx.pc = decodeCtx.pc
      ctx.spawnAt = cycle
      hart.microOpAllocPtr = (microOpId+1) & microOpIdMask
    }

    for (dispatch <- dispatches) if (dispatch.fire.toBoolean) {
      val hart = harts(dispatch.hartId.toInt)
      val ctx = hart.microOp(dispatch.microOpId.toInt)
      assert(ctx.executeLaneId == -1 || ctx.executeLaneId == dispatch.laneId)
      ctx.executeLaneId = dispatch.laneId
      ctx.issueAt = cycle
    }

    for (execute <- executes) if (execute.fire.toBoolean) {
      val hart = harts(execute.hartId.toInt)
      val ctx = hart.microOp(execute.microOpId.toInt)
      ctx.executeAts(execute.stageId) = cycle
      if (ctx.spawned) assert(ctx.executeLaneId == execute.laneId)
    }

    for(v <- vwb if v.memoryIssue.toBoolean) {
      val hart = harts(0)
      hart.openVector(hart.microOp(v.uopId.toInt))
    }

    if (loadExecute.fire.toBoolean) {
      val hartId = loadExecute.hartId.toInt
      val hart = harts(hartId)
      val uopId = loadExecute.uopId.toInt
      val uop = hart.microOp(uopId)
      val address = loadExecute.address.toLong
      val bytes = 1 << loadExecute.size.toInt
      uop.loadValid = !isVectorMemory(uop.instruction)
      uop.loadData = (loadExecute.data.toBigInt & ((BigInt(1) << bytes*8)-1)).toBytes(bytes*8)
      uop.loadLqId = uopId & 0xF
      uop.lsuAddress = address
      if(isVectorMemory(uop.instruction)) {
        val record = hart.openVector(uop)
        require(record.loads.size < vectorAccessMax, "too many vector load accesses")
        val access = new VectorAccess(16 + record.loads.size, address, uop.loadData.clone())
        record.loads += access
        val event: TraceBackend => Unit = b => {
          b.loadExecute(hart.hartId, access.id, access.address, access.length, access.data)
          b.loadCommit(hart.hartId, access.id)
        }
        if(record.accessHeld) record.accessEvents += event else backends.foreach(event)
      } else if(!nativeCacheless) {
        hart.beforeScalar(address, bytes)
        backends.foreach(_.loadExecute(hart.hartId, uop.loadLqId, address, bytes, uop.loadData))
      }
    }

    if (storeCommit.fire.toBoolean) {
      val hartId = storeCommit.hartId.toInt
      val uopId = storeCommit.uopId.toInt
      val hart = harts(hartId)
      val uop = hart.microOp(uopId)
      val address = storeCommit.address.toLong
      val bytes = 1 << storeCommit.size.toInt
      uop.storeValid = !isVectorMemory(uop.instruction)
      uop.storeData = (storeCommit.data.toBigInt & ((BigInt(1) << bytes*8)-1)).toBytes(bytes*8)
      uop.storeSqId = storeCommit.storeId.toInt
      uop.lsuAddress = address
      uop.lsuLen = bytes
      uop.lsuAmo = storeCommit.amo.toBoolean
      if(isVectorMemory(uop.instruction)) {
        val record = hart.openVector(uop)
        require(!hart.vectorStores.contains(uop.storeSqId), "vector store ID reused before broadcast")
        val id = (scalarStoreIds until vectorStoreIdEnd).find(!hart.liveVectorStoreIds.contains(_)).get
        // A store as wide as the L1 word may be a beat whose byte mask enables only its elements
        val enabled = if (storeCommit.mask != null && bytes == storeCommit.maskBytes) storeCommit.mask.toLong else -1l
        val access = new VectorAccess(id, address, uop.storeData.clone(), enabled)
        record.stores += access
        hart.vectorStores(uop.storeSqId) = access
        hart.liveVectorStoreIds += id
        access.owner = record
        val event: TraceBackend => Unit = b => {
          b.storeExecute(hart.hartId, id, access.address, access.length, access.data, access.mask)
          b.storeCommit(hart.hartId, id)
        }
        if(record.accessHeld) record.accessEvents += event else backends.foreach(event)
      } else if(!uop.lsuAmo) {
        hart.beforeScalar(address, bytes)
        backends.foreach(_.storeExecute(hart.hartId, uop.storeSqId, address, bytes, uop.storeData))
      }
    }

    if (storeConditional.fire.toBoolean) {
      val hartId = storeConditional.hartId.toInt
      val uopId = storeConditional.uopId.toInt
      val hart = harts(hartId)
      val uop = hart.microOp(uopId)
      val miss = storeConditional.miss.toBoolean
      if (miss) uop.storeValid = false
      uop.isSc = true
      uop.scFailure = miss
    }




    csr.foreach (csr => if (csr.valid.toBoolean) {
      val hartId = csr.hartId.toInt
      val uopId = csr.uopId.toInt
      val hart = harts(hartId)
      val uop = hart.microOp(uopId)
      uop.csrValid = true
      uop.csrAddress = csr.address.toInt
      uop.csrWriteDone = csr.writeDone.toBoolean
      uop.csrReadDone = csr.readDone.toBoolean
      uop.csrWriteData = csr.write.toBigInt.toBytes(64)
      uop.csrReadData = csr.read.toBigInt.toBytes(64)
      // Vector CSRs report the stored value, after the write
      for (v <- vwb if vectorCsrs.contains(uop.csrAddress)) {
        val stored = uop.csrAddress match {
          case 0x008 => v.vstart.toLong
          case 0x009 => v.vxsat.toBoolean.toInt.toLong
          case 0x00A => v.vxrm.toLong
          case 0x00F => v.vxrm.toLong << 1 | v.vxsat.toBoolean.toInt
        }
        uop.csrWriteData = BigInt(stored).toBytes(64)
      }
    })

    for (v <- vwb) {
      if(vectorQueue) {
        val events = v.queueEvents.toInt
        if(events != 0) for(i <- vectorQueueEvents.indices if (events >> i & 1) != 0) vectorQueueEvents(i) += 1
      }
      if(vectorEngine) {
        val hart = harts(0)
        val e = v.engineTaps
        require(!e.error.toBoolean, "vector engine reported a bus error")
        if(e.access.toBoolean) {
          val tag = hart.vectorEngineTags(e.accessSlot.toInt).get
          val address = e.accessAddress.toLong
          val data = e.accessData.toBigInt.toBytes(e.accessData.getWidth)
          val enabled = e.accessMask.toBigInt
          if(e.accessStore.toBoolean) {
            val id = hart.vectorReports.allocateStoreId()
            val mask = enabled.toBytes(((data.length + 7) / 8) * 8)
            hart.vectorReports.store(tag, id, address, data, mask)
            hart.vectorReports.broadcast(tag, id)
          } else {
            // Report only enabled lanes, grouping adjacent bytes into one access.
            var i = 0
            while(i < data.length) {
              if(!enabled.testBit(i)) i += 1
              else {
                val first = i
                while(i < data.length && enabled.testBit(i)) i += 1
                hart.vectorReports.load(tag, address + first, data.slice(first, i))
              }
            }
          }
          hart.vectorEngineAccesses += 1
        }
      }
      if(vectorQueue && v.queueAccept.toBoolean) {
        val hart = harts(0)
        val uop = hart.microOp(v.uopId.toInt)
        require(uop.vectorTag.isEmpty, "vector instruction accepted twice")
        val slot = v.queueAcceptTag.toInt
        queueEvent(() => {
          val tag = hart.vectorTag(uop)
          require(hart.vectorQueueAccepts % vectorTagCount == slot, "vector queue tag differs from the accept order")
          hart.vectorQueueAccepts += 1
          hart.vectorRtlTags(slot) = Some(tag)
        })
      }
      if(vectorDeferEarly && vectorReportSignals.get.unitStart.toBoolean) {
        val hart = harts(0)
        val uop = hart.microOp(v.uopId.toInt)
        if(VectorTraceBuffer.queued(uop.instruction)) queueEvent(() => { hart.vectorTag(uop); () })
      }
      // The unit write, then the load write of the same cycle (on its own port when present)
      def vrfWrite(address : Int, data : BigInt, byteMask : BigInt, asLoad : Boolean) : Unit = {
        val reg = address * vectorBeatBytes / vectorBytes
        val offset = address * vectorBeatBytes % vectorBytes
        val mask = Array.fill((vectorBytes + 7) / 8)(0.toByte)
        for (b <- 0 until vectorBeatBytes if byteMask.testBit(b)) {
          vectorShadow(reg)(offset + b) = (data >> (8 * b)).toByte
          val index = offset + b
          mask(index / 8) = (mask(index / 8) | (1 << (index % 8))).toByte
        }
        val write = (reg, mask, vectorShadow(reg).clone())
        if(asLoad && vectorEngine && v.engineTaps.write.toBoolean) {
          val hart = harts(0)
          hart.vectorReports.write(hart.vectorEngineTags(v.engineTaps.writeSlot.toInt).get, reg, mask, write._3)
          hart.vectorEngineWrites += 1
        } else if(asLoad) harts(0).openVector(harts(0).microOp(v.memoryUopId.toInt)).writes += write
        else {
          val hart = harts(0)
          val uop = hart.microOp(v.uopId.toInt)
          if(vectorQueue && v.queueRunning.toBoolean) {
            val slot = v.queueWriteTag.toInt
            queueEvent(() => hart.vectorReports.write(hart.vectorRtlTags(slot).get, reg, mask, write._3))
          } else if(vectorDeferEarly && VectorTraceBuffer.queued(uop.instruction)) {
            queueEvent(() => hart.vectorReports.write(hart.vectorTag(uop), reg, mask, write._3))
          } else uop.vectorWrites += write
        }
      }
      if (v.vrfWriteValid.toBoolean) vrfWrite(v.vrfWriteAddress.toInt, v.vrfWriteData.toBigInt, v.vrfWriteMask.toBigInt,
        !vectorLoadWritePort && (if(vectorMemoryOverlap) v.memoryWrite else v.memoryComplete).toBoolean)
      if (vectorLoadWritePort && v.loadPortValid.toBoolean) vrfWrite(v.loadPortAddress.toInt, v.loadPortData.toBigInt, v.loadPortMask.toBigInt, true)
      if(vectorDeferEarly && vectorReportSignals.get.unitDone.toBoolean) {
        val hart = harts(0)
        val uop = hart.microOp(v.uopId.toInt)
        if(VectorTraceBuffer.queued(uop.instruction)) {
          val saturation = (v.vxsat.toBoolean || vectorReportSignals.get.unitSaturated.toBoolean).toInt
          queueEvent(() => hart.vectorReports.complete(hart.vectorTag(uop), saturation))
        }
      }
      if(vectorQueue && v.queueComplete.toBoolean) {
        val slot = v.queueRunningTag.toInt
        val saturation = (v.vxsat.toBoolean || v.vxsatSet.toBoolean).toInt
        queueEvent(() => harts(0).vectorReports.complete(harts(0).vectorRtlTags(slot).get, saturation))
      }
      if (v.fire.toBoolean) {
        val uop = harts(0).microOp(v.uopId.toInt)
        uop.vectorValid = true
        uop.vectorVxsat = (v.vxsat.toBoolean || v.vxsatSet.toBoolean).toInt
        if (v.configValid.toBoolean && !v.memoryComplete.toBoolean) {
          uop.vectorCsrWrites += 0xC20 -> v.configVl.toLong
          uop.vectorCsrWrites += 0xC21 -> v.configVtype.toLong
        }
        if (v.vstartValid.toBoolean && !v.memoryComplete.toBoolean) uop.vectorCsrWrites += 0x008 -> v.vstartValue.toLong
        // Saturation only ever sets the sticky vxsat; report it when it changes
        if (v.vxsatSet.toBoolean && !v.vxsat.toBoolean && !(vectorQueue && v.queueComplete.toBoolean)) uop.vectorCsrWrites += 0x009 -> 1L
      }
      if(v.memoryComplete.toBoolean && v.vstartValid.toBoolean && !(vectorEngine && v.engineTaps.commit.toBoolean)) {
        val hart = harts(0)
        hart.openVector(hart.microOp(v.memoryUopId.toInt)).vstart = Some(v.vstartValue.toLong)
      }
      if(v.memoryComplete.toBoolean && v.configValid.toBoolean && !(vectorEngine && v.engineTaps.commit.toBoolean)) {
        val hart = harts(0)
        hart.openVector(hart.microOp(v.memoryUopId.toInt)).config = Some((v.configVl.toLong, v.configVtype.toLong))
      }
      // VS changes under the oldest instruction in flight, before its commit, except a Dirty set by an unfenced uop
      val hart = harts(0)
      if (vectorVsAtCommit && v.vsDirtyUop.toBoolean && hart.vs != 3 && !hart.vsDirtyPending) {
        hart.microOp(v.uopId.toInt).vectorDirty = true
        hart.vsDirtyPending = true
      }
      val vs = v.vs.toInt
      if (vs != hart.vs) {
        hart.vs = vs
        if (!(vs == 3 && hart.vsDirtyPending)) backends.foreach(_.writeVs(hart.hartId, vs))
      }
    }

    for (port <- rfWrites) if (port.valid.toBoolean) {
      val hart = harts(port.hartId.toInt)
      val ctx = hart.microOp(port.uopId.toInt)
      port.port.rfSpec match {
        case IntRegFile => {
          ctx.integerWriteValid = true
          ctx.integerWriteData = BigInt(xlenExtends(port.data.toLong)).toBytes(64)
        }
        case FloatRegFile => {
          ctx.floatWriteValid = true
          ctx.floatWriteData = port.data.toBigInt.toBytes(flen).padTo(16, 0xff.toByte)
        }
      }
    }


    for(bus <- lsuClpb) {
      if(bus.cmd.valid.toBoolean && bus.cmd.ready.toBoolean){
        val trace = new ProbeTraceLsu
        trace.sizel2 = bus.cmd.size.toInt
        trace.write = bus.cmd.write.toBoolean
        trace.address = bus.cmd.address.toLong
        trace.size = 1 << trace.sizel2
        trace.io = bus.cmd.io.toBoolean
        trace.fromHart = bus.cmd.fromHart.toBoolean
        trace.threadId = bus.cmd.hartId.toInt
        if(trace.fromHart) trace.hartId = hartsIds(trace.threadId)
        trace.uopId = bus.cmd.uopId.toInt
        trace.amoEnable = bus.cmd.amoEnable != null && bus.cmd.amoEnable.toBoolean
        trace.amoOp = if(bus.cmd.amoOp != null) bus.cmd.amoOp.toInt else 0
        val offset = trace.address.toInt & (bus.p.dataWidth/8 - 1)
        trace.data = if(trace.write) bus.cmd.data.toBigInt.toBytes(bus.p.dataWidth).slice(offset, offset + trace.size) else Array.fill[Byte](trace.size)(0)
        val transactionId = bus.cmd.id.toInt
        assert(pendingLsu.get(transactionId) == null)
        pendingLsu.get(transactionId) = trace
      }

      if (bus.rsp.valid.toBoolean) {
        val transactionId = bus.rsp.id.toInt
        val trace = pendingLsu.get(transactionId)
        assert(trace != null)
        pendingLsu.get(transactionId) = null
        if(trace.fromHart && trace.io){
          if(!trace.write){
            val offset = trace.address.toInt & (bus.p.dataWidth/8 - 1)
            trace.data = bus.rsp.data.toBigInt.toBytes(bus.p.dataWidth).slice(offset, offset + trace.size)
          }
          trace.error = bus.rsp.error.toBoolean
          if(isVectorMemory(harts(trace.threadId).microOp(trace.uopId).instruction)) trace.mask = (1 << trace.size) - 1
          // An older uop may retire in this same cycle, so the access waits for its own uop
          harts(trace.threadId).microOp(trace.uopId).ioAccesses += trace
        } else if(nativeCacheless && trace.fromHart && !bus.rsp.error.toBoolean) {
          import LsuCachelessBusAmo._
          val hart = harts(trace.threadId)
          val uop = hart.microOp(trace.uopId)
          val offset = trace.address.toInt & (bus.p.dataWidth/8 - 1)
          val loadData = bus.rsp.data.toBigInt.toBytes(bus.p.dataWidth).slice(offset, offset + trace.size)
          val writeData = trace.data
          def loadExecute(): Unit = {
            harts(trace.hartId).beforeScalar(trace.address, trace.size)
            backends.foreach(_.loadExecute(trace.hartId, trace.uopId & 0xF, trace.address, trace.size, loadData))
          }
          def storeExecute(data: Array[Byte]): Unit = {
            harts(trace.hartId).beforeScalar(trace.address, trace.size)
            backends.foreach(_.storeExecute(trace.hartId, uop.storeSqId, trace.address, trace.size, data))
          }
          def storeBroadcast() = backends.foreach(_.storeBroadcast(trace.hartId, uop.storeSqId))
          if(!trace.amoEnable) {
            if(trace.write) storeBroadcast() else loadExecute()
          } else trace.amoOp match {
            case LR => loadExecute()
            case SC => if(!bus.rsp.scMiss.toBoolean) {
              storeExecute(writeData)
              storeBroadcast()
            }
            case amoOp =>
              loadExecute()
              // rsp.data carries the old memory value returned to rd; the native TestBench response has no field for the post-AMO memory value, so recompute it here with the shared pure helper.
              def bytesToLong(data: Array[Byte]) = data.zipWithIndex.map { case (value, index) => (value.toLong & 0xFFL) << index*8 }.reduce(_ | _)
              val finalWrite = VexiiRiscvProbe.amoWriteValue(amoOp, trace.size, bytesToLong(writeData), bytesToLong(loadData))
              val finalWriteBytes = (BigInt(finalWrite) & ((BigInt(1) << trace.size*8)-1)).toBytes(trace.size*8)
              storeExecute(finalWriteBytes)
              storeBroadcast()
          }
        }
      }
    }

    for(learn <- learns) if(learn.valid.toBoolean){
      val hart = harts(learn.hartId.toInt)
      val ctx = hart.microOp(learn.uopId.toInt)
      val isBranch = learn.isBranch.toBoolean
      val wasWrong = learn.wasWrong.toBoolean.toInt
      val taken = learn.taken.toBoolean.toInt

      val stats = hart.jbStats.getOrElseUpdate(learn.pcOnLastSlice.toLong, new JbStats)
      stats.count += 1
      stats.failed += wasWrong
      stats.taken += taken
      if (isBranch) {
        hart.branchStats.count += 1
        hart.branchStats.failed += wasWrong
        hart.branchStats.taken += taken
      }
    }

    for(port <- completions) if(port.valid.toBoolean){
      val hart = harts(port.hartId.toInt)
      val microOpId = port.uopId.toInt
      val microOp = hart.microOp(microOpId)
      // Intermediate elements complete without retiring the shared uop context; retries retire only their pass.
      if(microOp.spawned && (!isVectorMemory(microOp.instruction) || port.commit.toBoolean || port.trap.toBoolean)) {
        microOp.completionAt = cycle
        microOp.retireAt = cycle + 1
        microOp.trap = port.trap.toBoolean
        microOp.commit = port.commit.toBoolean
      }
    }

    for(port <- flushes) if(port.valid.toBoolean){
      val hart = harts(port.hartId.toInt)
      if(port.withUopId){
        val self = port.self.toBoolean
        val uopId = port.uopId.toInt
        var ptr = (uopId + (!self).toInt) & microOpIdMask
        val until = hart.microOpAllocPtr
        while (ptr != until) {
          val opCtx = hart.microOp(ptr)
          if (opCtx.spawned && opCtx.flushAt == -1) opCtx.flushAt = cycle
          opCtx.commit = false
          ptr = (ptr + 1) & microOpIdMask
        }
      }
    }
    for(v <- vwb if vectorEngine) {
      val hart = harts(0)
      val e = v.engineTaps
      if(e.done.toBoolean) {
        val slot = e.doneSlot.toInt
        hart.vectorReports.completeMemory(hart.vectorEngineTags(slot).get)
        hart.vectorEngineTags(slot) = None
        hart.vectorEngineDone += 1
      }
      if(e.commit.toBoolean) {
        val slot = e.commitSlot.toInt
        val uop = hart.microOp(v.memoryUopId.toInt)
        require(hart.vectorEngineTags(slot).isEmpty, "vector engine reused a live slot")
        require(uop.vectorMemoryTag.isEmpty, "vector memory instruction committed twice")
        val tag = hart.vectorReports.accept(memory = true)
        hart.vectorEngineTags(slot) = Some(tag)
        uop.vectorMemoryTag = Some(tag)
        if(e.commitDirty.toBoolean && hart.vs != 3 && !hart.vsDirtyPending) {
          uop.vectorDirty = true
          hart.vsDirtyPending = true
        }
        require(v.vstartValid.toBoolean, "engine commit has no vstart update")
        uop.vectorCsrWrites += 0x008 -> v.vstartValue.toLong
        hart.vectorEngineCommits += 1
      }
    }
    // A retiring memory instruction precedes a coincident younger queue accept.
    for(hart <- harts; record <- Option(hart.vectorRecord) if hart.canDeferMemory(record.uop) && record.traceTag.isEmpty)
      record.traceTag = Some(hart.vectorReports.accept(memory = true))
    queueEvents.foreach(_())
    interrupts.check()
  }


  def checkCommits(): Unit = {
    val wfi = proxies.wfi.toInt
    for((hart, localHartId) <- harts.zipWithIndex) {
      if(((wfi >> localHartId) & 1) != 0){
        hart.lastCommitAt = cycle
      }
      if (checkLiveness && hart.lastCommitAt + livenessThreshold < cycle) {
        val status = if (hart.microOpAllocPtr != hart.microOpRetirePtr) f"waiting on uop 0x${hart.microOpRetirePtr}%X" else f"last uop id 0x${hart.lastUopId}%X"
        simFailure(f"Vexii hasn't committed anything for too long, $status")
      }

      def flushDueTraps(): Unit = {
        while (hart.pendingTraps.nonEmpty && hart.pendingTraps.head._3 == hart.microOpRetirePtr) {
          val (interrupt, cause, _, epc, tval) = hart.pendingTraps.dequeue()
          emitTrap(hart, interrupt, cause, epc, tval)
        }
      }
      flushDueTraps()
      while (hart.microOpRetirePtr != hart.microOpAllocPtr && hart.microOp(hart.microOpRetirePtr).done) {
        import hart._
        val uopId = hart.microOpRetirePtr
        val uop = hart.microOp(uopId)
        val deferred = withVectorDeferral && uop.didCommit && uop.vectorValid &&
          (if(vectorQueue) uop.vectorTag.nonEmpty else VectorTraceBuffer.queued(uop.instruction))
        val deferredMemory = isVectorMemory(uop.instruction) && (uop.vectorMemoryTag.nonEmpty || hart.canDeferMemory(uop))
        if(withVectorDeferral && uop.didCommit) {
          val config = (uop.instruction & 0x707F) == 0x7057
          val vectorObserver = isVectorInstruction(uop.instruction) && !config && !deferred && !deferredMemory
          val memoryObserver = withVectorMemoryDeferral && VectorTraceBuffer.memoryObserver(uop.instruction, uop.csrWriteDone)
          val csrObserver = uop.csrValid && VectorTraceBuffer.csrObserver(uop.csrAddress, uop.csrWriteDone)
          if(vectorScalarSources && isVectorScalarResult(uop.instruction)) hart.vectorReports.flushReadyPrefix()
          else if(vectorMemoryOverlap && isVectorMemory(uop.instruction) && !deferredMemory) {
            hart.vectorReports.flushReadyPrefix()
            if(withVectorMemoryDeferral) hart.vectorReports.drain(committedOnly = true, memoryOnly = true)
          } else if(vectorObserver || csrObserver) hart.vectorReports.drain(committedOnly = true)
          else if(memoryObserver) hart.vectorReports.drain(committedOnly = true, memoryOnly = true) // Only memory tags must be released here.
        }
        for (io <- uop.ioAccesses) backends.foreach(_.ioAccess(hartId, io))
        if (uop.vectorDirty) {
          backends.foreach(_.writeVs(hartId, 3))
          hart.vsDirtyPending = false
        }
        if (uop.spawned) {
          val fetch = hart.fetch(uop.fetchId)
          val decode = hart.decode(uop.decodeId)

          hart.lastUopId = uopId
          hart.konataThread.foreach(_.cycleLock = fetch.spawnAts(0))

          uop.toKonata(hart)
          // A younger uop can complete with TRAP before the older trap flushes it
          if (uop.trap && uop.flushAt == -1) hart.lastTrapInstruction = uop.instruction
          if (uop.didCommit) {
            lastCommitAt = cycle
            val memoryTag = if(uop.vectorMemoryTag.nonEmpty) uop.vectorMemoryTag
                            else if(isVectorMemory(uop.instruction)) hart.emitVector(deferredMemory) else None
            hart.commits += 1
            if (uop.loadValid) {
              hart.beforeScalar(uop.lsuAddress, uop.loadData.length)
              backends.foreach(_.loadCommit(hartId, uop.loadLqId))
            }
            if (uop.isSc) {
              backends.foreach(_.storeConditional(hartId, uop.scFailure))
            }
            if (uop.storeValid) {
              hart.beforeScalar(uop.lsuAddress, uop.lsuLen)
              if(uop.lsuAmo && !nativeCacheless){
                backends.foreach(_.storeExecute(hart.hartId, uop.storeSqId, uop.lsuAddress, uop.lsuLen, uop.storeData))
              }
              backends.foreach(_.storeCommit(hartId, uop.storeSqId))
            }
            if (uop.integerWriteValid) {
              backends.foreach(_.writeRf(hartId, 0, 32, uop.integerWriteData))
            }
            if (uop.floatWriteValid) {
              backends.foreach(_.writeRf(hartId, 1, 32, uop.floatWriteData))
            }
            if (uop.csrValid) {
              if (uop.csrReadDone) backends.foreach(_.readRf(hartId, 4, uop.csrAddress, uop.csrReadData))
              if (uop.csrWriteDone) backends.foreach(_.writeRf(hartId, 4, uop.csrAddress, uop.csrWriteData))
            }
            for ((address, value) <- uop.vectorCsrWrites if !deferred || address != 0x009) backends.foreach(_.writeRf(hartId, 5, address, BigInt(value).toBytes(64)))
            memoryTag.foreach(hart.vectorReports.beforeCommit)
            if(deferred) hart.vectorReports.beforeCommit(hart.vectorTag(uop))
            else for ((reg, mask, data) <- uop.vectorWrites) backends.foreach(_.writeVrf(hartId, reg, mask, data))
            if(uop.commit) backends.foreach(_.commit(hartId, uop.pc, uop.instruction))
            memoryTag.foreach(tag => hart.vectorReports.afterCommit(tag, cycle))
            if(deferred) {
              hart.vectorReports.afterCommit(uop.vectorTag.get, cycle)
              if(!vectorDeferEarly && !vectorQueue) {
                for((reg, mask, data) <- uop.vectorWrites) hart.vectorReports.write(uop.vectorTag.get, reg, mask, data)
                hart.vectorReports.complete(uop.vectorTag.get, uop.vectorVxsat)
              }
              hart.vectorReports.tick(cycle)
            }
            if (autoStoreBroadcast && !nativeCacheless && uop.storeValid) {
              backends.foreach(_.storeBroadcast(hartId, uop.storeSqId))
            }
            if(!uop.trap) commitsCallbacks.foreach(_(hartId, uop.pc))
          }
          uop.clear()
        }
        hart.microOpRetirePtr = (hart.microOpRetirePtr + 1) & microOpIdMask
        flushDueTraps()
      }
    }
  }

  def checkBroadcasts(): Unit = {
    import proxies.storeBroadcast
    if (storeBroadcast.fire.toBoolean && !vwb.exists(v => vectorEngine && v.engineTaps.storeBroadcast.toBoolean)) {
      val hartId = storeBroadcast.hartId.toInt
      val hart = harts(hartId)
      val sqId = storeBroadcast.storeId.toInt
      if(!hart.vectorStoreBroadcast(sqId)) backends.foreach(_.storeBroadcast(hart.hartId, sqId))
    }
  }

  // Synchronous traps of vector instructions also report the written xepc/xtval
  def emitTrap(hart : HartCtx, interrupt : Boolean, cause : Int, epc : Long, tval : Long): Unit = {
    if(withVectorDeferral) hart.vectorReports.drain()
    if(hart.vectorRecord != null) {
      require(!interrupt && pcExtends(epc) == pcExtends(hart.vectorRecord.pc), "trap changed open vector identity")
      hart.emitVector()
    }
    if (vwb.nonEmpty && !interrupt && isVectorInstruction(hart.lastTrapInstruction)) {
      backends.foreach(_.trap(hart.hartId, interrupt, cause, epc, tval))
    } else {
      backends.foreach(_.trap(hart.hartId, interrupt, cause))
    }
  }

  def checkTraps(): Unit = {
    for(trap <- proxies.trap) if(trap.fire.toBoolean){
      val hart = harts(trap.hartId)
      val epc = vwb.map(_.trapEpc.toLong).getOrElse(0l)
      val tval = vwb.map(_.trapTval.toLong).getOrElse(0l)
      if (hart.microOpRetirePtr == hart.microOpAllocPtr && hart.pendingTraps.isEmpty) {
        emitTrap(hart, trap.interrupt.toBoolean, trap.cause.toInt, epc, tval)
      } else {
        hart.pendingTraps.enqueue((trap.interrupt.toBoolean, trap.cause.toInt, hart.microOpAllocPtr, epc, tval))
      }
    }
  }

  var cycle = 1l
  cpu.clockDomain.onSamplings {
    if(enabled) {
      checkPipelines()
      checkCommits()
      if(!autoStoreBroadcast) checkBroadcasts()
      checkTraps()
      if(withVectorDeferral) harts.foreach(_.vectorReports.tick(cycle))
    }
    cycle += 1l
    if ((cycle & 0x3FFFl) == 0) flush()
  }
}
