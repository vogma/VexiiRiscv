package vexiiriscv.execute.lsu

import spinal.core._
import spinal.core.fiber.Handle
import spinal.core.sim.SimDataPimper
import spinal.lib
import spinal.lib._
import spinal.lib.bus.tilelink.M2sTransfers
import spinal.lib.bus.tilelink.coherent.{FlushBus, FlushParam}
import spinal.lib.fsm.{State, StateMachine}
import spinal.lib.misc.pipeline._
import spinal.lib.misc.plugin.FiberPlugin
import spinal.lib.system.tag.PmaRegion
import vexiiriscv.decode.{Decode, DecoderService}
import vexiiriscv.decode.Decode.UOP
import vexiiriscv.memory.{AddressTranslationPortUsage, AddressTranslationReq, AddressTranslationService, DBusAccessService, PmaLoad, PmaLoadExecute, PmaLogic, PmaPort, PmaStore, PmpPortParameter, PmpService}
import vexiiriscv.misc.{AddressToMask, LsuTriggerService, PerformanceCounterService, PrivilegedPlugin, TrapArg, TrapReason, TrapService}
import vexiiriscv.riscv.Riscv.{FLEN, LSLEN, XLEN}
import vexiiriscv.riscv._
import vexiiriscv.schedule.{DispatchPlugin, ScheduleService}
import vexiiriscv.{Global, riscv}
import vexiiriscv.execute._
import vexiiriscv.execute.lsu.AguPlugin._
import vexiiriscv.execute.lsu.LsuL1.{HAZARD}

import scala.collection.mutable.ArrayBuffer
import vexiiriscv.execute.vector.VectorLsuService
object LsuL1CmdOpcode extends SpinalEnum{
  val LSU, ACCESS, STORE_BUFFER, FLUSH, PREFETCH = newElement()
}

case class LsuL1Cmd() extends Bundle {
  val op = LsuL1CmdOpcode()
  val address = LsuL1.MIXED_ADDRESS()
  val size = LsuL1.SIZE() // AGU sizes zero-extended; a wide vector word may be larger
  val load, store, execute, atomic = Bool()
  val clean, invalidate = Bool()
  val guest = Bool()
  val storeId = Decode.STORE_ID()
}

case class StoreBufferOp(withMask : Boolean = false) extends Bundle {
  val address = Global.PHYSICAL_ADDRESS()
  val data = LsuL1.WRITE_DATA()
  val size = LsuL1.SIZE()
  val storeId = Decode.STORE_ID(); val mask = withMask generate LsuL1.MASK() // byte mask of vector builds with beats
}

case class LsuTimingParameter(var addressAt : Int = 0,
                              var triggerAt : Int = 1,
                              var pmaAt : Int = 1,
                              var ctrlAt : Int = 2,
                              var wbAt : Int = 2,
                              var addressLength : Int = 1)

/**
 * The LsuPlugin does many things :
 * - Handle the AGU (Address Generation Unit)
 * - Interface with the L1 cache
 * - Handle the MMU integration
 * - Implement the PMA checks(Physical Memory Access)
 * - Implement the IO accesses
 * - Implement the AMO/LR/SC instructions
 * - Implement a store buffer
 * - Implement the prefetching request
 * - Implement RISC-V debug triggers related to memory load/store
 *
 * So, it has a lot of different functionalities which sometimes are tightly coupled together in order to reduce area and increase FMax
 * which can make it challenging to read.
 */
class LsuPlugin(var layer : LaneLayer,
                var withZaamo : Boolean,
                var withZalrsc : Boolean,
                var translationStorageParameter: Any,
                var translationPortParameter: Any,
                var pmpPortParameter : Any,
                var softwarePrefetch: Boolean,
                var withCbm: Boolean,
                val timingParameter: LsuTimingParameter,
                var withLlcFlush : Boolean = false,
                var storeRs2At : Int = 0, //Note that currently, it only apply for integer store (not float store)
                var storeBufferSlots : Int = 0,
                var storeBufferOps : Int = 0, val withVector : Boolean = false, val vectorElen : Int = 32, val vectorBeat : Boolean = false, val vectorProbe : Boolean = false, override val vectorCheck : Boolean = false, override val vectorEngine : Boolean = false) extends FiberPlugin with DBusAccessService with LsuCachelessBusProvider with LsuService with CmoService with VectorLsuService{
  import timingParameter._

  if(withLlcFlush) assert(withCbm)
  def withL1Cmb = withCbm && !withLlcFlush
  def withAtomics = withZaamo || withZalrsc

  override def accessRefillCount: Int = 0
  override def accessWake: Bits = B(0)

  override def withSoftwarePrefetch: Boolean = softwarePrefetch
  override def getLsuCachelessBus(): LsuCachelessBus = logic.bus
  override def lsuCommitProbe: Flow[LsuCommitProbe] = logic.commitProbe
  override def getBlockSize: Int = LsuL1.LINE_BYTES.get; override def vectorWordWidth: Int = LsuL1.CPU_DATA_WIDTH.get; override def vectorStoreBufferPtrWidth: Int = log2Up(storeBufferOps max 1) + 1

  // bus refer to the IO memory bus
  def busParam = LsuCachelessBusParam(
    addressWidth = Global.PHYSICAL_WIDTH,
    dataWidth = Riscv.LSLEN,
    hartIdWidth = Global.HART_ID_WIDTH,
    uopIdWidth = Decode.UOP_ID_WIDTH,
    withAmo = false, // AMO are only supported on the cached memory space
    pendingMax = 1
  )

  val tagWidth = 6
  val SB_PTR = Payload(UInt(log2Up(storeBufferOps) + 1 bits))
  // Interface with the store buffer
  case class StoreBufferPush() extends Bundle {
    val slotOh = Bits(storeBufferSlots bits) // Specifies which address slots if being concerned
    val tag = Bits(tagWidth bits)
    val op = StoreBufferOp(vectorBeat)
  }
  case class StoreBufferPop() extends Bundle {
    val ptr = SB_PTR()
    val op = StoreBufferOp(vectorBeat)
  }

  val logic = during setup new Area{
    assert(!(storeBufferSlots != 0 ^ storeBufferOps != 0))
    val withStoreBuffer = storeBufferSlots != 0

    /* Get reference to the concerned plugins, as well as retains from of them from elaborating */
    val elp = host.find[ExecuteLanePlugin](_ == layer.lane)
    val ifp = host.find[IntFormatPlugin](_.lane == layer.lane)
    val srcp = host.find[SrcPlugin](_.layer == layer)
    val ats = host.find[AddressTranslationService](!_.isShadowMmu)
    val sats = host.find[AddressTranslationService](_.isShadowMmu)
    val ps = host[PmpService]
    val ts = host[TrapService]
    val ss = host[ScheduleService]
    val ds = host[DecoderService]
    val pp = host[PrivilegedPlugin]
    val cap = host[CsrAccessPlugin]
    val pcs = host.get[PerformanceCounterService]
    val hp = host.get[PrefetcherPlugin]
    val fpwbp = host.findOption[WriteBackPlugin](p => p.lane == layer.lane && p.rf == FloatRegFile)
    val buildBefore = retains(elp.pipelineLock, ats.portsLock, sats.portsLock, ps.portsLock)
    val earlyLock = retains(List(ats.storageLock, sats.storageLock) ++ pcs.map(_.elaborationLock).toList)
    val retainer = retains(List(elp.uopLock, srcp.elaborationLock, ifp.elaborationLock, ts.trapLock, ss.elaborationLock, cap.csrLock, ds.elaborationLock) ++ fpwbp.map(_.elaborationLock))
    awaitBuild()

    // * Instanciate a few hardware interfaces *
    val translationStorage = ats.newStorage(translationStorageParameter, PerformanceCounterService.DCACHE_TLB_CYCLES)
    val shadowTranslationStorage = sats.newStorage(translationStorageParameter, PerformanceCounterService.DCACHE_TLB_CYCLES)
    val fpwb = fpwbp.map(_.createPort(wbAt))

    val events = pcs.map(p => new Area {
      val waiting = p.createEventPort(PerformanceCounterService.DCACHE_WAITING)
      waiting := False
    })

    earlyLock.release()

    val trapPort = ts.newTrap(layer.lane.getExecuteAge(ctrlAt), Execute.LANE_AGE_WIDTH)
    val flushPort = ss.newFlushPort(layer.lane.getExecuteAge(ctrlAt), laneAgeWidth = Execute.LANE_AGE_WIDTH, withUopId = true)
    val frontend = new AguFrontend(layer, host, withRvcbm = withCbm, withVector = withVector, vectorElen = vectorElen)
    val commitProbe = Flow(LsuCommitProbe(vectorProbe)) // Used by the hardware prefetching plugin to learn about the software behavior
    val vector = withVector generate new VectorLsuHooks(LsuPlugin.this, frontend, ds)
    // Extends the instruction specifications done by the AGU with sign extensions and flush behavior
    val iwb = ifp.access(wbAt)
    val amos = frontend.amoUops
    for(load <- frontend.writingRf ++ amos){
      val op = layer(load)
      op.mayFlushUpTo(ctrlAt) // page fault / trap / L1 hazard / store queue hazard / ...
      op.dontFlushFrom(ctrlAt+1) //The +1 make the assumption that if a flush happen it is the first cycle in ctrlAt. Also, io access wait one cycle before starting

      Rvi.loadSpec.get(load) match {
        case Some(spec) =>
          ifp.addMicroOp(iwb, op)
          spec.signed match {
            case false => ifp.zeroExtend(iwb, op, spec.width)
            case true => ifp.signExtend(iwb, op, spec.width)
          }
        case None =>
      }
    }

    for(cbm <- frontend.cbms){
      val op = layer(cbm)
      op.mayFlushUpTo(ctrlAt)
      op.dontFlushFrom(ctrlAt+1)
      op.setCompletion(wbAt)
    }

    fpwbp.foreach(_.addMicroOp(fpwb.get, layer, frontend.writeRfFloat))
    for(fp <- frontend.writeRfFloat) {
      val spec = layer(fp)
      spec.setCompletion(wbAt)
    }

    for(store <- frontend.writingMem ++ amos){
      val op = layer(store)
      val isInt = store.resources.exists {
        case RfResource(IntRegFile, RS2) => true
        case _ => false
      }
      op.mayFlushUpTo(ctrlAt)
      op.dontFlushFrom(ctrlAt+1)
      op.addRsSpec(RS2, isInt.mux(storeRs2At, 0)) // Only int late usage works, not the float ones (scheduler reasons)
    }

    val FENCE = Payload(Bool())
    val LSU_PREFETCH = Payload(Bool())

    frontend.uopList.foreach(layer(_).addDecoding(FENCE -> False, LSU_PREFETCH -> False))
    layer.add(Rvi.FENCE).mayFlushUpTo(ctrlAt).setCompletion(ctrlAt).addDecoding(frontend.dec(SEL -> True, FENCE -> True, LSU_PREFETCH -> False))
    elp.setDecodingDefault(FENCE, False)

    for(uop <- frontend.writingMem if layer(uop).completion.isEmpty) layer(uop).setCompletion(ctrlAt)

    val spf = softwarePrefetch generate new Area{
      val pr = layer.add(Rvi.PREFETCH_R)
      val pw = layer.add(Rvi.PREFETCH_W)
      for(op <- List(pr,pw)) {
        op.setCompletion(ctrlAt)
        op.addDecoding(frontend.dec(SEL -> True, LOAD -> True, STORE -> Bool(op == pw), FENCE -> False, LSU_PREFETCH -> True))
        frontend.srcPlugin.specify(op, List(SrcKeys.Op.ADD, SrcKeys.SRC1.RF, SrcKeys.SRC2.S))
      }
    }

    retainer.release()

    val cbmCsr = withCbm generate new Area{
      val privilege = pp.getPrivilege(0)
      val isGuest = PrivilegeMode.isGuest(privilege)
      val rawPrivilege = PrivilegeMode.mode(privilege)

      val invalIntoClean = False

      def xenvcfg(at: Int) = new Area{
        val cbie = RegInit(B"00")
        val cbcfe = RegInit(B"0")
        cap.readWrite(at, 4 -> cbie, 6 -> cbcfe)

        def denied(ctrlLane: CtrlLaneApi) = (ctrlLane(INVALIDATE) && cbie === 0) || (ctrlLane(CLEAN) && cbcfe === 0)
      }

      ds.addMicroOpDecodingDefault(CLEAN, False)
      ds.addMicroOpDecodingDefault(INVALIDATE, False)
      ds.addMicroOpDecoding(Rvi.CBM_CLEAN, CLEAN, True)
      ds.addMicroOpDecoding(Rvi.CBM_FLUSH, CLEAN, True)
      ds.addMicroOpDecoding(Rvi.CBM_INVALIDATE, INVALIDATE, True)

      val menvcfg = xenvcfg(CSR.MENVCFG)
      val senvcfg = pp.implementSupervisor generate xenvcfg(CSR.SENVCFG)
      val henvcfg = pp.implementHypervisor generate xenvcfg(CSR.HENVCFG)

      invalIntoClean.setWhen(rawPrivilege =/= PrivilegeMode.M && menvcfg.cbie === 1)
      if (pp.implementSupervisor) invalIntoClean.setWhen(rawPrivilege === PrivilegeMode.U && senvcfg.cbie === 1)
      if (pp.implementHypervisor) invalIntoClean.setWhen(isGuest && henvcfg.cbie === 1)

      ds.addIllegalCheck{ ctrlLane => privilege =/= PrivilegeMode.M && menvcfg.denied(ctrlLane) }
      if (pp.implementSupervisor) ds.addIllegalCheck{ ctrlLane => privilege === PrivilegeMode.U && senvcfg.denied(ctrlLane) }

      if (pp.implementHypervisor) ds.addVirtualInstructionCheck { ctrlLane =>
        val vsCheck = privilege === PrivilegeMode.VS && henvcfg.denied(ctrlLane)
        val vuCheck = privilege === PrivilegeMode.VU && (henvcfg.denied(ctrlLane) || senvcfg.denied(ctrlLane))
        !menvcfg.denied(ctrlLane) && (vsCheck || vuCheck)
      }
    }

    val hsl = pp.implementHypervisor generate new Area {
      val privCheck = pp.getPrivilege(0) === PrivilegeMode.U && !pp.hart(0).h.status.hu
      val virtCheck = PrivilegeMode.isGuest(pp.getPrivilege(0))

      ds.addIllegalCheck(ctrlLane => ctrlLane(GUEST) && privCheck)
      ds.addVirtualInstructionCheck(ctrlLane => ctrlLane(GUEST) && virtCheck)
      ds.addMicroOpDecodingDefault(GUEST, False)

      var ops = ArrayBuffer(
        Rvh.HLV_B, Rvh.HLV_H, Rvh.HLV_W,
        Rvh.HLV_BU, Rvh.HLV_HU,
        Rvh.HLVX_HU, Rvh.HLVX_WU,
        Rvh.HSV_B, Rvh.HSV_H, Rvh.HSV_W
      )
      if (XLEN.get == 64) ops ++= List(Rvh.HLV_D, Rvh.HLV_WU, Rvh.HSV_D)

      for (op <- ops) ds.addMicroOpDecoding(op, GUEST, True)
    }

    val injectCtrl = elp.ctrl(0)
    val inject = new injectCtrl.Area {
      SIZE := Decode.UOP(Const.funct3Range).asUInt.resized
      if(Riscv.LSU_SIZE_WIDTH > 2) SIZE.msb clearWhen(!Decode.UOP(2))
    }

    val bus = master(LsuCachelessBus(busParam)).simPublic()
    val llcFlushAddressWidth = XLEN.get max Global.PHYSICAL_WIDTH.get
    val llcBus = withLlcFlush generate master(FlushBus(FlushParam(llcFlushAddressWidth, 0)))

    accessRetainer.await()
    val l1 = LsuL1; val cachedBits = LsuL1.CPU_DATA_WIDTH.get; val wideAccess = cachedBits > LSLEN.get // L1 words wider than scalar accesses
    val FROM_ACCESS = Payload(Bool())
    val FROM_LSU = Payload(Bool())
    val FROM_WB = Payload(Bool())
    val FORCE_PHYSICAL = Payload(Bool())
    val FROM_PREFETCH = Payload(Bool()); val vengine = vectorEngine generate new LsuVectorEngine(vectorEnginePort.get, cachedBits)
    val MMU_FAILURE, MMU_PAGE_FAULT = Payload(Bool()); val PMP_UPPER_FAULT = Payload(Bool()) // wide L1 word: PMP denies its upper LSLEN half
    val GUEST_MMU_FAILURE, GUEST_MMU_PAGE_FAULT = Payload(Bool())

    // Area which can be used to wait until the L1 finish the refills which triggered the wait.
    class L1Waiter extends Area {
      val refill = Reg(l1.WAIT_REFILL)
      val valid = RegInit(False) clearWhen ((refill & ~l1.REFILL_BUSY).orR)

      def capture(node : NodeBaseApi) = {
        import node._
        when(l1.WAIT_REFILL.orR) {
          this.valid := True
          this.refill := l1.WAIT_REFILL
        }
      }
    }

    def p2t(that : UInt) = B(that(tagWidth, log2Up(LsuL1.LINE_BYTES) bits))


    val storeBuffer = withStoreBuffer generate new Area {
      assert(isPow2(storeBufferOps))

      val push = Flow(StoreBufferPush()) // Used when a store do a cache miss, but the cpu commits the instruction
      val pop = Stream(StoreBufferPop()) // To retry a failed store

      val ops = new Area {
        val mem = Mem.fill(storeBufferOps)(StoreBufferOp(vectorBeat))
        val pushPtr, popPtr, freePtr = Reg(SB_PTR) init (0)
        val full = (pushPtr ^ freePtr ^ storeBufferOps) === 0 // Assumes storeBufferOps is a power of 2
        val occupancy = pushPtr - freePtr

        // Implement the pipeline which generate store retry commands (the pop interface)
        val pip = new StagePipeline(){
          val inserter = new Area(0){
            valid := popPtr =/= pushPtr
            SB_PTR := popPtr
            val doRead = isFiring
            popPtr := popPtr + U(doRead)
          }
          val read = new Area(1){
            val OPS = insert(mem.readSync(popPtr.resized, inserter.doRead))
          }
          val extracter = new Area(2){
            arbitrateTo(pop)
            pop.op := read.OPS
            pop.ptr := SB_PTR
          }
        }
      }

      val tagRange = tagWidth + log2Up(LsuL1.LINE_BYTES) -1 downto log2Up(LsuL1.LINE_BYTES)
      val TAG = Payload(Bits(tagWidth bits))
      // Store which memory block addresses (cache line big) are currently in the store buffer
      val slots = for(slotId <- 0 until storeBufferSlots) yield new Area {
        val valid = RegInit(False)
        val ptr = Reg(SB_PTR)
        val tag = Reg(TAG)
      }
      val slotsFree = slots.map(!_.valid).orR
      val slotsFreeFirst = B(OHMasking.firstV2(B(slots.map(!_.valid))))

      // Populate the store buffer
      when(push.fire){
        ops.mem.write(ops.pushPtr.resized, push.op)
        ops.pushPtr := ops.pushPtr + U(push.fire)
        slots.onMask(push.slotOh){slot =>
          slot.valid := True
          slot.ptr   := ops.pushPtr
          slot.tag   := push.tag
        }
      }

      // Implement some hardware capable of holding the CPU, this is used when the store buffer is starting to be too full
      // to give priority to the store buffer drain instead of being interrupted by the software usage of the LSU
      val holdHart = new Area{
        val wordPerLine = LsuL1.LINE_BYTES*8/XLEN
        val threshold = Math.max(storeBufferOps - wordPerLine, storeBufferOps/2)
        val waitIt = RegInit(False) clearWhen (slotsFree && ops.occupancy <= threshold)
        host[DispatchPlugin].haltDispatchWhen(waitIt)
        events.foreach(_.waiting setWhen(waitIt))
      }

      val waitL1 = new L1Waiter() // Used when the store buffer is waiting of a cache line refill
      val empty = slots.map(!_.valid).andR
    }

    invalidationRetainer.await()
    // Can flush the whole data cache when no memory coherency is implemented. This is used by the fence.i instruction.
    val flusher = !l1.coherency generate new StateMachine {
      val IDLE = makeInstantEntry()
      val SB_DRAIN = withStoreBuffer generate new State()
      val CMD, COMPLETION = new State()
      val arbiter = StreamArbiterFactory().transactionLock.lowerFirst.buildOn(invalidationPorts.map(_.cmd))
      val cmdCounter = Reg(UInt(log2Up(l1.SETS) + 1 bits))
      val inflight = (addressAt+addressLength to ctrlAt).map(elp.execute).map(e => e(l1.SEL) && e(l1.FLUSH)).orR
      val waiter = Reg(cloneOf(l1.WRITEBACK_BUSY.get))

      IDLE.whenIsActive{
        cmdCounter := 0
        when(arbiter.io.output.valid) {
          goto(withStoreBuffer.mux(SB_DRAIN, CMD))
        }
      }
      if(withStoreBuffer) SB_DRAIN.whenIsActive {
        when(storeBuffer.empty){
          goto(CMD)
        }
      }
      CMD.whenIsActive{
        when(cmdCounter.msb && !inflight) {
          waiter := l1.WRITEBACK_BUSY
          goto(COMPLETION)
        }
      }
      arbiter.io.output.ready := False
      COMPLETION.whenIsActive{
        waiter := waiter & l1.WRITEBACK_BUSY
        when(!waiter.orR){
          arbiter.io.output.ready := True
          goto(IDLE)
        }
      }
    }

    // When memory coherency is implemented and we execute a fence.i instruction, we still need to ensure that the store buffer
    // is drained before letting the instruction cache fetch stuff.
    val coherentFlusher = l1.coherency.get generate new Area{
      invalidationPorts.foreach(_.cmd.ready := withStoreBuffer.mux(storeBuffer.empty, True))
    }

    // Handle the interface to the RISC-V debug hardware triggers
    val onTrigger = new elp.Execute(triggerAt){
      val bus = host[LsuTriggerService].getLsuTriggerBus
      bus.hartId  := Global.HART_ID
      bus.load    := l1.LOAD || l1.EXECUTE
      bus.store   := l1.STORE
      bus.virtual := l1.MIXED_ADDRESS
      bus.size    := l1.SIZE.resized

      val HITS = insert(if (vectorSplit) vector.triggerHits(this, bus) else bus.hits)
      val HIT = insert(if (vectorSplit) apply(HITS).orR else bus.hits.orR)
    }

    // Collect the different request and interface them with the L1 cache as well as the MMU
    val onAddress0 = new elp.Execute(addressAt){
      FORCE_PHYSICAL := (if (vectorEngine) FROM_ACCESS || FROM_WB || vengine.FROM_ENGINE else FROM_ACCESS || FROM_WB)
      val LOAD_MMU = insert(LOAD || CLEAN || INVALIDATE)
      val request = AddressTranslationReq(
        PRE_ADDRESS    = l1.MIXED_ADDRESS,
        LOAD           = LOAD_MMU,
        STORE          = STORE,
        EXECUTE        = EXECUTE,
        FORCE_GUEST    = GUEST,
        FORCE_PHYSICAL = FORCE_PHYSICAL
      )
      val translationPort = ats.newTranslationPort(
        nodes = Seq(elp.execute(addressAt).down, elp.execute(addressAt+1).down),
        req = request,
        usage = AddressTranslationPortUsage.LOAD_STORE,
        portSpec = translationPortParameter,
        storageSpec = translationStorage
      ); val range = vectorCheck generate new VectorRangeLsu(LsuPlugin.this, vector, ats, translationStorage, request)

      when(GUEST) {
        bypass(SIZE) := Decode.UOP(27 downto 26).asUInt.resized
      }

      val ports = ArrayBuffer[Stream[LsuL1Cmd]]()

      // Accesses coming explicitly from the software
      val ls = new Area {
        val prefetchOp = Decode.UOP(24 downto 20)
        val port = ports.addRet(Stream(LsuL1Cmd()))
        port.valid := (if (withVector) isValid && SEL && vector.access(this) else isValid && SEL)
        port.address := (if (withVector) vector.address(this, srcp.ADD_SUB.asUInt) else srcp.ADD_SUB.asUInt).resized
        port.size := (if (withVector) vector.size(this) else apply(SIZE).resized)
        port.load := LOAD
        port.store := STORE
        port.execute := EXECUTE
        port.atomic := ATOMIC
        port.clean := withCbm.mux(CLEAN || INVALIDATE && cbmCsr.invalIntoClean, False)
        port.invalidate := withCbm.mux(INVALIDATE, False)
        port.guest := GUEST
        port.op := LsuL1CmdOpcode.LSU
        if(softwarePrefetch) when(LSU_PREFETCH) { port.op := LsuL1CmdOpcode.PREFETCH }

        val storeId = Reg(Decode.STORE_ID) init (0)
        storeId := storeId + U(port.fire)
        port.storeId := storeId
      }

      // Accesses coming from the MMU (in practice)
      val access = dbusAccesses.nonEmpty generate new Area {
        assert(dbusAccesses.size == 1)
        val waiter = new L1Waiter
        val sbWaiter = withStoreBuffer.mux(RegInit(False) clearWhen(storeBuffer.empty), False)
        val cmd = dbusAccesses.head.cmd
        val port = ports.addRet(Stream(LsuL1Cmd()))
        port.arbitrationFrom(cmd.haltWhen(waiter.valid || sbWaiter))
        port.address := cmd.address.resized
        port.size := cmd.size.resized
        port.load := True
        port.store := False
        port.execute := False
        port.atomic := False
        port.clean := False
        port.invalidate := False
        port.guest := False
        port.op := LsuL1CmdOpcode.ACCESS
        port.storeId := 0

        host[DispatchPlugin].haltDispatchWhen(sbWaiter)
      }

      // Accesses coming from the TrapPlugin (ex : fence.i)
      val flush = (flusher != null) generate new Area {
        val port = ports.addRet(Stream(LsuL1Cmd()))
        port.valid := flusher.isActive(flusher.CMD) && !flusher.cmdCounter.msb
        port.address := (flusher.cmdCounter << log2Up(l1.LINE_BYTES)).resized
        port.size := 0
        port.load := False
        port.store := False
        port.execute := False
        port.atomic := False
        port.clean := False
        port.invalidate := False
        port.guest := False
        port.op := LsuL1CmdOpcode.FLUSH
        port.storeId := 0
        when(port.fire) {
          flusher.cmdCounter := flusher.cmdCounter + 1
        }
      }

      // Accesses coming from the hardware prefetcher
      val fromHp = hp.nonEmpty generate new Area {
        val feed = hp.get.io.get
        val port = ports.addRet(Stream(LsuL1Cmd()))
        if (vectorEngine) port.arbitrationFrom(feed.haltWhen(vengine.io.starving)) else port.arbitrationFrom(feed)
        port.op := LsuL1CmdOpcode.PREFETCH
        port.address := feed.address
        port.store := feed.unique
        port.size := 0
        port.load := False
        port.execute := False
        port.atomic := False
        port.clean := False
        port.invalidate := False
        port.guest := False
        port.storeId := 0
      }

      // Accesses coming from the store buffer which attempts to retry a failed store
      val sb = withStoreBuffer generate new Area {
        val isHead = storeBuffer.pop.ptr === storeBuffer.ops.freePtr
        val flush = storeBuffer.waitL1.valid && !isHead
        val port = ports.addRet(Stream(LsuL1Cmd()))
        port.valid := storeBuffer.pop.valid && !storeBuffer.waitL1.valid && !flush
        port.address := storeBuffer.pop.op.address.resized
        port.size := storeBuffer.pop.op.size
        port.load := False
        port.store := True
        port.execute := False
        port.atomic := False
        port.clean := False
        port.invalidate := False
        port.guest := False
        port.op := LsuL1CmdOpcode.STORE_BUFFER
        storeBuffer.pop.ready := port.ready || flush
        port.storeId := storeBuffer.pop.op.storeId
      }; val engine = vectorEngine generate new Area { val waiter = new L1Waiter; val req = vengine.request(ports, waiter.valid, if (withStoreBuffer) storeBuffer.empty else True, withStoreBuffer); host[DispatchPlugin].haltDispatchWhen(req.sbWaiter || vengine.io.starving) }

      // Let's arbitrate all those request and connect the arbitered output to the pipeline / L1
      val arbiter = StreamArbiterFactory().noLock.lowerFirst.buildOn(ports)
      arbiter.io.output.ready := !elp.isFreezed()
      l1.SEL := arbiter.io.output.valid; if (vectorCheck) when(FROM_LSU && VECTOR && apply(vector.ELEMENT).check.enable) { l1.SEL := False }
      if(withLlcFlush) l1.SEL clearWhen(arbiter.io.output.clean || arbiter.io.output.invalidate) //Avoid enabling the L1 cache on flush
      l1.MIXED_ADDRESS := arbiter.io.output.address
      l1.MASK := (if (vectorBeat) vector.l1Mask(this, arbiter.io.output, if (withStoreBuffer) storeBuffer.pop.op.mask else null) else AddressToMask(arbiter.io.output.address, arbiter.io.output.size, cachedBits / 8))
      l1.SIZE := arbiter.io.output.size
      l1.LOAD := arbiter.io.output.load
      l1.EXECUTE := arbiter.io.output.execute
      l1.ATOMIC := arbiter.io.output.atomic
      l1.STORE := arbiter.io.output.store
      l1.CLEAN := arbiter.io.output.clean
      l1.INVALID := arbiter.io.output.invalidate
      l1.GUEST := arbiter.io.output.guest
      l1.PREFETCH := arbiter.io.output.op === LsuL1CmdOpcode.PREFETCH
      l1.FLUSH := arbiter.io.output.op === LsuL1CmdOpcode.FLUSH
      Decode.STORE_ID := arbiter.io.output.storeId
      FROM_ACCESS := (if (vectorEngine) arbiter.io.output.op === LsuL1CmdOpcode.ACCESS && !arbiter.io.chosenOH(engine.req.index) else arbiter.io.output.op === LsuL1CmdOpcode.ACCESS); if (vectorEngine) { vengine.FROM_ENGINE := arbiter.io.chosenOH(engine.req.index); vengine.TAG := engine.req.cmd.tag; vengine.DATA := engine.req.cmd.data; when(vengine.FROM_ENGINE) { l1.MASK := engine.req.cmd.mask } }
      FROM_WB := arbiter.io.output.op === LsuL1CmdOpcode.STORE_BUFFER
      FROM_LSU := arbiter.io.output.op === LsuL1CmdOpcode.LSU
      FROM_PREFETCH := arbiter.io.output.op === LsuL1CmdOpcode.PREFETCH
      when(!FROM_LSU){
        bypass(FENCE) := False
      }
      if(withStoreBuffer) SB_PTR := storeBuffer.pop.ptr
      val SB_DATA = withStoreBuffer generate insert(storeBuffer.pop.op.data)
      val STORE_BUFFER_EMPTY = withStoreBuffer generate insert(storeBuffer.empty)
    }

    val tpk = onAddress0.translationPort.keys

    val onAddress1 = new elp.Execute(addressAt+1) {
      l1.PHYSICAL_ADDRESS := tpk.TRANSLATED

      val LOAD_MMU = insert(LOAD || CLEAN || INVALIDATE)
      val request = AddressTranslationReq(
        /* TODO: this should be a real physical with */
        PRE_ADDRESS    = insert(tpk.TRANSLATED.resize(Global.MIXED_WIDTH)),
        LOAD           = LOAD_MMU,
        STORE          = STORE,
        EXECUTE        = EXECUTE,
        FORCE_GUEST    = GUEST,
        FORCE_PHYSICAL = FORCE_PHYSICAL
      )
      val translationPort = sats.newTranslationPort(
        nodes = Seq(elp.execute(addressAt+1).down, elp.execute(addressAt+2).down),
        req = request,
        usage = AddressTranslationPortUsage.LOAD_STORE,
        portSpec = translationPortParameter,
        storageSpec = shadowTranslationStorage
      )
    }
    val stpk = pp.implementHypervisor.mux(onAddress1.translationPort.keys, onAddress0.translationPort.keys)

    val onAddress2 = pp.implementHypervisor generate new elp.Execute(addressAt+2) {
      bypass(l1.PHYSICAL_ADDRESS) := stpk.TRANSLATED
    }

    val pmpPort = ps.createPmpPort(
      nodes = List.tabulate(ctrlAt+1)(elp.execute(_).down),
      physicalAddress = stpk.TRANSLATED,
      forceCheck = _(FROM_ACCESS),
      read = e => e(l1.LOAD) || (e(l1.EXECUTE) && e(l1.GUEST)),
      write = _(l1.STORE),
      execute = e => e(l1.EXECUTE) && e(l1.GUEST),
      portSpec = pmpPortParameter,
      storageSpec = null
    )

    for(eid <- addressAt + addressLength to ctrlAt) {
      val e = elp.execute(eid)
      e.up(l1.SEL).setAsReg().init(False)
      when(e(FROM_LSU) && !e.isValid) {
        e.bypass(l1.SEL) := False
      }
    }

    // Pre compute a few things to reduce the combinatorial path pressure on the ctrl stage.
    val preCtrl = new elp.Execute(ctrlAt-1){
      val MISS_ALIGNED = insert(if (withVector) vector.missAligned(this, (1 to log2Up(cachedBits / 8)).map(i => l1.SIZE === i && l1.MIXED_ADDRESS(i - 1 downto 0) =/= 0).orR) else (1 to log2Up(cachedBits / 8)).map(i => l1.SIZE === i && l1.MIXED_ADDRESS(i - 1 downto 0) =/= 0).orR)
      if(withCbm) MISS_ALIGNED clearWhen(l1.CLEAN || l1.INVALID)
      val IS_AMO = insert(SEL && l1.ATOMIC && l1.STORE && l1.LOAD)
    }

    val onPma = new elp.Execute(pmaAt){
      val cached = new PmaPort(Global.PHYSICAL_WIDTH, List(l1.LINE_BYTES), List(PmaLoad, PmaStore, PmaLoadExecute))
      val io = new PmaPort(Global.PHYSICAL_WIDTH, (0 to log2Up(Riscv.LSLEN / 8)).map(1 << _), List(PmaLoad, PmaStore, PmaLoadExecute))
      cached.cmd.address := stpk.TRANSLATED
      cached.cmd.op(0) := l1.STORE
      cached.cmd.op(1) := l1.EXECUTE
      io.cmd.address := stpk.TRANSLATED
      io.cmd.size := l1.SIZE.asBits.resized
      io.cmd.op(0) := l1.STORE
      io.cmd.op(1) := l1.EXECUTE

      val CACHED_RSP = insert(cached.rsp)
      val IO_RSP = insert(io.rsp)
      IO_RSP.fault.setWhen(l1.ATOMIC || FROM_ACCESS); if (vectorSplit) vector.ioFault(this, IO_RSP.fault); if (wideAccess) IO_RSP.fault.setWhen(l1.SIZE > log2Up(LSLEN.get / 8)) // IO stays LSLEN wide
      val IO = insert(if (vectorCheck) CACHED_RSP.fault && !IO_RSP.fault && !FENCE && !FROM_PREFETCH && !(VECTOR && apply(vector.ELEMENT).check.enable) else CACHED_RSP.fault && !IO_RSP.fault && !FENCE && !FROM_PREFETCH)
      val FROM_LSU_MSB_FAILED = insert(FROM_LSU && (if (withVector) vector.msbFailed(this, srcp.ADD_SUB.asUInt, tpk.ADDRESS_EXTENSION) else srcp.ADD_SUB.dropLow(Global.MIXED_WIDTH).asBools.map(_ =/= tpk.ADDRESS_EXTENSION).orR))
      MMU_PAGE_FAULT := tpk.PAGE_FAULT
      MMU_FAILURE := MMU_PAGE_FAULT || tpk.ACCESS_FAULT || tpk.REFILL || tpk.HAZARD || FROM_LSU_MSB_FAILED
      GUEST_MMU_PAGE_FAULT := stpk.PAGE_FAULT
      GUEST_MMU_FAILURE := GUEST_MMU_PAGE_FAULT || stpk.ACCESS_FAULT || stpk.REFILL || stpk.HAZARD
    }

    // The ctrl stage will take all the decisions, handle AMO/LR/SC and IO accesses as well
    // A loooot of things are happening here.
    val onCtrl = new elp.Execute(ctrlAt) {
      val lsuTrap = False; def pmpFault: Bool = if (wideAccess) apply(pmpPort.ACCESS_FAULT) || apply(PMP_UPPER_FAULT) else apply(pmpPort.ACCESS_FAULT)

      // Data which should be written to the memory, before being aligned to the memory address
      val writeData = Bits(cachedBits bits)
      writeData.assignDontCare()
      writeData(0, XLEN bits) := up(elp(IntRegFile, riscv.RS2))
      if(Riscv.withFpu) when(FLOAT){
        writeData(0, FLEN bits) := up(elp(FloatRegFile, riscv.RS2))
      }

      if (withVector) vector.storeData(this, writeData)
      val scMiss = Bool() // (Store Conditional miss)
      // Little state machine which handle IO accesses. Pipelined on all sides to avoid putting pressure on the FMax
      val io = new Area {
        // Give one cycle delay, allowing trap to happen before the IO access is emitted.
        val tooEarly = RegNext(True) clearWhen(elp.isFreezed()) init(False)

        val allowIt = RegNext(False) setWhen(!lsuTrap && !isCancel && FROM_LSU && !l1.CLEAN && !l1.INVALID) init(False)
        val doIt = isValid && l1.SEL && onPma.IO
        val doItReg = RegNext(doIt) init(False)

        val cmdSent = RegInit(False) setWhen (bus.cmd.fire) clearWhen (!elp.isFreezed())
        bus.cmd.valid := doItReg && !cmdSent && allowIt && !tooEarly
        bus.cmd.write := l1.STORE
        bus.cmd.address := l1.PHYSICAL_ADDRESS
        bus.cmd.data := l1.WRITE_DATA.resized // replicated, so the low word fits any scalar lane
        bus.cmd.size := l1.SIZE.resized
        bus.cmd.mask := (if (wideAccess) l1.MASK.subdivideIn(LSLEN / 8 bits)(l1.PHYSICAL_ADDRESS(log2Up(cachedBits / 8) - 1 downto log2Up(LSLEN / 8))) else l1.MASK: Bits)
        bus.cmd.io := True
        bus.cmd.fromHart := True
        bus.cmd.hartId := Global.HART_ID
        bus.cmd.uopId := Decode.UOP_ID

        val rsp = bus.rsp.toStream.halfPipe()
        rsp.ready := !elp.isFreezed()

        val freezeIt = doIt && (tooEarly || !rsp.valid && allowIt)
        elp.freezeWhen(freezeIt)

        l1.ackUnlock setWhen (cmdSent) //Ensure we don't create external lockup
      }

      // Extract the data from the memory read, into the wished register file format.
      val loadData = new Area {
        val input = io.cmdSent.mux[Bits](io.rsp.data, if (wideAccess) l1.READ_DATA.subdivideIn(LSLEN bits)(l1.MIXED_ADDRESS(log2Up(cachedBits / 8) - 1 downto log2Up(LSLEN / 8))) else l1.READ_DATA: Bits)
        val splitted = input.subdivideIn(8 bits)
        val shifted = Bits(LSLEN bits)
        val wordBytes = LSLEN / 8

        // Generate minimal mux to move from a wide aligned memory read to the register file shifter representation
        for (i <- 0 until wordBytes) {
          val srcSize = 1 << (log2Up(wordBytes) - log2Up(i + 1))
          val srcZipped = splitted.zipWithIndex.filter { case (v, b) => b % (wordBytes / srcSize) == i }
          val src = srcZipped.map(_._1)
          val range = log2Up(wordBytes) - 1 downto log2Up(wordBytes) - log2Up(srcSize)
          val sel = l1.MIXED_ADDRESS(range)
          shifted(i * 8, 8 bits) := src.read(sel)
        }
        val RESULT = insert(shifted)
      }

      // Translate the register file data into the memory friendly format.
      // So for instance, let's say the want to write 0xABCD on a given 16 bits location on a 64 bits memory bus,
      // then hardware will generate 0xABCD_ABCD_ABCD_ABCD, allowing the write to happen with every aligned byte mask possible.
      val storeData = new Area {
        val mapping = for(size <- 0 to log2Up(cachedBits / 8)) yield {
          val w = (1 << size) * 8
          size -> writeData(0, w bits).#*(cachedBits / w)
        }
        l1.WRITE_DATA := l1.SIZE.muxListDc(mapping)
      }

      val SC_MISS = insert(scMiss)

      if (!withZalrsc) {
        scMiss := False
        l1.lockPort.valid := False
        l1.lockPort.address := 0
      }

      // Implements the AMO ALU.
      val amo = withZaamo generate new Area {
        val srcBuffer = RegNext[Bits](loadData.RESULT.resize(XLEN bits))
        val alu = new AtomicAlu(
          op = UOP(29, 3 bits),
          swap = UOP(27),
          mem = srcBuffer,
          rf = up(elp(IntRegFile, riscv.RS2)),
          isWord = l1.SIZE === 2
        )
        val aluBuffer = RegNext(alu.result)

        when(preCtrl.IS_AMO) {
          writeData(aluBuffer.bitsRange) := aluBuffer
        }

        val delay = History(!elp.isFreezed(), 1 to 2)
        val freezeIt = isValid && preCtrl.IS_AMO && delay.orR
        elp.freezeWhen(freezeIt) //Note that if the refill is faster than 2 cycle, it may create issues
      }

      // Implements the reservation logic (LR/SC).
      val lrsc = withZalrsc generate new Area {
        assert(Global.HART_COUNT.get == 1)
        val capture = False // True when the software ask a reservation (load reserve)
        val reserved = RegInit(False)
        val address = Reg(l1.PHYSICAL_ADDRESS)
        val isSc = l1.ATOMIC && l1.STORE && !l1.LOAD
        val addressCheck = address === l1.PHYSICAL_ADDRESS

        when(!elp.isFreezed() && isValid && FROM_LSU && l1.SEL && !lsuTrap && !onPma.IO) {
          when(l1.STORE) { // All stores (including AMO) stay here so they never reach the LR capture below
            reserved clearWhen(isSc || addressCheck) // SC always clears the reservation; other stores only clear a matching reservation
          } elsewhen(apply(l1.ATOMIC)) {
            capture := True // Load Reserve
          }
        }
        scMiss := !reserved || !addressCheck
        l1.lockPort.valid := reserved
        l1.lockPort.address := address

        val age = Reg(UInt(6 bits)) //Will make the reservation die after 2**(bits-1) cycles
        when(!age.msb && !elp.isFreezed()){
          // It only age when the pipeline isn't freezed for 2 reasons :
          // - Else we may lose the reservation at the same time we are processing a store condition => transient cases
          // - If a LR is followed by a divide instruction (for example), this will slow down things and ensure we have a chance to pass
          age := age + 1
        }

        when(age.msb || io.cmdSent || l1.freezeUnlock){ // io.cmdSent ensure we do not create external deadlock
          reserved := False
          age := 0
        }
        when(capture && (reserved || age >= 8)){ //age >= 8 Ensure we don't prevent forward progression of other agents
          reserved  := !reserved //Toggling the reservation is a way to ensure reservation changes are notified by the LsuL1 (not great)
          address :=  l1.PHYSICAL_ADDRESS
          age := 0
        }
      }

      // Compute a few flags / condition for the store buffer handling
      val wb = withStoreBuffer generate new Area {
        when(FROM_WB) {
          l1.WRITE_DATA := onAddress0.SB_DATA
        }
        val tag = p2t(LsuL1.PHYSICAL_ADDRESS)
        val hits = B(storeBuffer.slots.map(s => s.valid && s.tag === tag)) // Check if the current instruction collide with the store queue slots.
        val hit = hits.orR
        val compatibleOp = if (vectorCheck) FROM_LSU && l1.STORE && !l1.ATOMIC && !onPma.IO && !(VECTOR && apply(vector.ELEMENT).check.enable) else FROM_LSU && l1.STORE && !l1.ATOMIC && !onPma.IO // The current instruction may eventually be pushed to the store queue
        val notFull = !storeBuffer.ops.full && (storeBuffer.slotsFree || hit)
        val allowed = notFull && compatibleOp // The current store can be pushed to the store queue
        val slotOh = hits | storeBuffer.slotsFreeFirst.andMask(!hit) // Find which store buffer slot to assign to the current store instruction
        val loadHazard = (l1.LOAD || l1.EXECUTE) && hit // Store buffer to load hazard detected. Vexii doesn't implement store buffer to load bypass.
        val selfHazard = FROM_WB && SB_PTR =/= storeBuffer.ops.freePtr // The store retry isn't the one at the head of the store buffer.
      }

      // Handle all the different trap cases
      val traps = new Area {
        flushPort.valid := False
        flushPort.hartId := Global.HART_ID
        flushPort.uopId := Decode.UOP_ID
        flushPort.laneAge := Execute.LANE_AGE
        flushPort.self := False

        trapPort.valid := False
        trapPort.hartId := Global.HART_ID
        trapPort.laneAge := Execute.LANE_AGE
        trapPort.tval := Global.expendPc(l1.MIXED_ADDRESS, Global.TVAL_WIDTH).asBits //PC RESIZED
        trapPort.tval2 := tpk.TRANSLATED.asBits.dropLow(2).resized
        trapPort.exception.assignDontCare()
        trapPort.code.assignDontCare()
        trapPort.arg.allowOverride() := 0

        val accessFault = (onPma.CACHED_RSP.fault).mux[Bool](io.rsp.valid && io.rsp.error, l1.FAULT) || pmpFault
        when(accessFault) {
          lsuTrap := True
          trapPort.exception := True
          trapPort.code := CSR.MCAUSE_ENUM.LOAD_ACCESS_FAULT
          trapPort.code(1) setWhen (l1.STORE)
        }

        val l1Failed = l1.SEL && (!onPma.CACHED_RSP.fault && (l1.HAZARD || (l1.MISS || l1.MISS_UNIQUE) && (l1.LOAD || l1.EXECUTE || l1.STORE)))
        when(withStoreBuffer.mux((l1Failed || wb.hit) && !wb.allowed, l1Failed)) {
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.REDO
        }

        if(withL1Cmb) when(l1.CBM_REDO) {
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.REDO
        }

        val pmaFault = onPma.CACHED_RSP.fault && onPma.IO_RSP.fault
        when(pmaFault) {
          lsuTrap := True
          trapPort.exception := True
          trapPort.code := CSR.MCAUSE_ENUM.LOAD_ACCESS_FAULT
          trapPort.code(1) setWhen (l1.STORE)
        }

        when(MMU_PAGE_FAULT) {
          lsuTrap := True
          trapPort.exception := True
          trapPort.code := CSR.MCAUSE_ENUM.LOAD_PAGE_FAULT
          trapPort.code(1) setWhen (l1.STORE)
        }

        when(tpk.ACCESS_FAULT) {
          lsuTrap := True
          trapPort.exception := True
          trapPort.code := CSR.MCAUSE_ENUM.LOAD_ACCESS_FAULT
          trapPort.code(1) setWhen (l1.STORE)
        }

        trapPort.arg(0, 2 bits) := (B(l1.EXECUTE) ## B(l1.STORE)).mux(
          0 -> B(TrapArg.LOAD, 2 bits),
          1 -> B(TrapArg.STORE, 2 bits),
          default -> B(TrapArg.FETCH_LSU, 2 bits)
        )
        trapPort.arg(2) := l1.GUEST
        trapPort.arg(3, ats.getStorageIdWidth() bits) := ats.getStorageId(translationStorage)
        if (pp.implementHypervisor) trapPort.arg(3 + ats.getStorageIdWidth(), sats.getStorageIdWidth() bits) := sats.getStorageId(shadowTranslationStorage)
        when(tpk.REFILL) { // Could be ignored for llc flush
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.MMU_REFILL
        }
        when(tpk.HAZARD) {
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.REDO
        }
        when(onPma.FROM_LSU_MSB_FAILED) {
          lsuTrap := True
          trapPort.exception := True
          trapPort.code := CSR.MCAUSE_ENUM.LOAD_ACCESS_FAULT
          trapPort.code(1) setWhen (STORE)
          trapPort.code(3) setWhen (!tpk.BYPASS_TRANSLATION)
          if (Global.TVAL_WIDTH.get > Global.VIRTUAL_WIDTH.get) {
            // Only flip when the mark when it is in translation
            trapPort.tval(Global.VIRTUAL_WIDTH.get) := !l1.MIXED_ADDRESS.msb
          }
        }
        if(pp.implementHypervisor) when(!MMU_FAILURE) {
          when(stpk.PAGE_FAULT) {
            lsuTrap := True
            trapPort.exception := True
            trapPort.code := CSR.MCAUSE_ENUM.LOAD_GUEST_PAGE_FAULT
            trapPort.code(1) setWhen (l1.STORE)
          }

          when(stpk.ACCESS_FAULT) {
            lsuTrap := True
            trapPort.exception := True
            trapPort.code := CSR.MCAUSE_ENUM.LOAD_ACCESS_FAULT
            trapPort.code(1) setWhen (l1.STORE)
          }

          when(stpk.REFILL) {
            lsuTrap := True
            trapPort.exception := False
            trapPort.code := TrapReason.SMMU_REFILL
          }
          when(stpk.HAZARD) {
            lsuTrap := True
            trapPort.exception := False
            trapPort.code := TrapReason.REDO
          }
        }
        when(preCtrl.MISS_ALIGNED) {
          lsuTrap := True
          trapPort.exception := True
          trapPort.code := l1.STORE.mux[Bits](CSR.MCAUSE_ENUM.STORE_MISALIGNED, CSR.MCAUSE_ENUM.LOAD_MISALIGNED).andMask(preCtrl.MISS_ALIGNED).resized
        }

        when(onTrigger.HIT && !onPma.FROM_LSU_MSB_FAILED) {
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.DEBUG_TRIGGER
          trapPort.tval := onTrigger.HITS.resized
        }
      }

      if(withStoreBuffer) {
        storeBuffer.push.valid := False
        storeBuffer.push.slotOh := wb.slotOh
        storeBuffer.push.tag := wb.tag
        storeBuffer.push.op.address := l1.PHYSICAL_ADDRESS
        storeBuffer.push.op.data := LsuL1.WRITE_DATA
        storeBuffer.push.op.size := LsuL1.SIZE
        storeBuffer.push.op.storeId := Decode.STORE_ID; if (vectorBeat) storeBuffer.push.op.mask := l1.MASK
      }

      when(FENCE || FROM_PREFETCH){
        lsuTrap := False
      }

      // memory fences while the store buffer isn't drained are handled by retrying the fence later.
      val fenceTrap = new Area{
        val enable = False
        val doIt = (l1.ATOMIC || FENCE) && enable
        val doItReg = RegInit(False) setWhen(doIt) clearWhen(!elp.isFreezed())

        when(doIt || doItReg) {
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.REDO
        }

        if(withStoreBuffer) enable.setWhen((!storeBuffer.empty || !onAddress0.STORE_BUFFER_EMPTY))
      }

      val onLlcFlush = withLlcFlush generate new Area{
        val llcFlushBuffer = cloneOf(llcBus.cmd)
        llcBus.cmd <-/< llcFlushBuffer

        val flushPendingMax = 16
        assert(isPow2(flushPendingMax))

        val flushTokens = Reg(UInt(log2Up(flushPendingMax + 1) bits)) init(flushPendingMax)
        val flushFull = flushTokens === 0
        val flushEmpty = flushTokens.msb
        val flushEmptyBuffer = RegNextWhen(flushTokens.msb && !llcFlushBuffer.fire, isReady) init(False)
        flushTokens := flushTokens - U(llcFlushBuffer.fire) + U(llcBus.rsp.fire)

        llcFlushBuffer.valid := isValid && SEL && !lsuTrap && !isCancel && (l1.CLEAN || l1.INVALID)
        llcFlushBuffer.address := l1.PHYSICAL_ADDRESS.resized

        val redo = (!llcFlushBuffer.ready || flushFull) && (l1.CLEAN || l1.INVALID)
        when(redo) {
          lsuTrap := True
          trapPort.exception := False
          trapPort.code := TrapReason.REDO
        }

        llcBus.rsp.ready := True

        when(l1.ATOMIC || FENCE || l1.LOAD || l1.EXECUTE){
          fenceTrap.doIt.setWhen(!flushEmptyBuffer)
        }
      }

      val cmbTrap = withL1Cmb generate new Area{
        val cmbTrigger = RegNextWhen(isValid && SEL && (l1.CLEAN || l1.INVALID), !elp.isFreezed()) init(False)
        val pendingWritebacks = Reg(LsuL1.WRITEBACK_BUSY.get) init(0)
        pendingWritebacks := (pendingWritebacks & LsuL1.WRITEBACK_BUSY.orMask(elp.isFreezed())) | LsuL1.WRITEBACK_BUSY.andMask(cmbTrigger)
        val pending = cmbTrigger || pendingWritebacks.orR

        val valid = (l1.ATOMIC || FENCE || l1.LOAD || l1.EXECUTE) && pending
        when(valid) {
          fenceTrap.doIt := True
        }
      }; val rangeResult = vectorCheck generate onAddress0.range.result(this, onAddress0.translationPort, onPma.CACHED_RSP)
      if (withVector) vector.complete(this, lsuTrap, trapPort, loadData.RESULT, if (withStoreBuffer) storeBuffer.empty else True, l1.READ_DATA, !tpk.REFILL && !tpk.HAZARD && (onPma.CACHED_RSP.fault || l1.FAULT || pmpFault || MMU_PAGE_FAULT || tpk.ACCESS_FAULT || onPma.FROM_LSU_MSB_FAILED || preCtrl.MISS_ALIGNED || onTrigger.HIT), if (vectorCheck) rangeResult.failure else null, if (vectorCheck) rangeResult.hazard else null)
      when(isValid && SEL) {
        val t = when(lsuTrap) {
          trapPort.valid := True
          flushPort.valid := True
          bypass(Global.TRAP) := True
          bypass(Global.COMMIT) := False
        }
        if(withStoreBuffer) {
          t.elsewhen((traps.l1Failed || wb.hit) && wb.allowed && down.isFiring){
            storeBuffer.push.valid   := True
          }
          when(wb.compatibleOp && !wb.notFull) {
            storeBuffer.holdHart.waitIt := True
          }
        }
      }

      val mmuNeeded = FROM_LSU || FROM_PREFETCH

      // Prevents side effects on the L1 in various cases.
      val abords, skipsWrite = ArrayBuffer[Bool]()
      abords += l1.HAZARD
      abords += l1.FLUSH_HAZARD
      abords += !l1.FLUSH && onPma.CACHED_RSP.fault
      abords += FROM_LSU && (!isValid || isCancel || FENCE)
      abords += mmuNeeded && (MMU_FAILURE || GUEST_MMU_FAILURE)
      abords += FROM_LSU && (fenceTrap.doIt || fenceTrap.doItReg)
      if(withStoreBuffer && withL1Cmb) abords += (l1.CLEAN || l1.INVALID) && wb.hit
      if(withStoreBuffer) abords += wb.loadHazard || wb.selfHazard; if (vectorEngine) abords += vengine.FROM_ENGINE && !vengine.io.accept // an access issued before a retry
      val engineOverlap = vectorEngine generate (isValid && SEL && FROM_LSU && !VECTOR && !FENCE && (l1.LOAD || l1.STORE) && vengine.io.scalar.hit); if (vectorEngine) { abords += engineOverlap; when(engineOverlap) { lsuTrap := True; trapPort.exception := False; trapPort.code := TrapReason.REDO } } // a scalar access into a pending vector transfer retries
      skipsWrite += l1.MISS || l1.MISS_UNIQUE
      skipsWrite += l1.FAULT
      skipsWrite += preCtrl.MISS_ALIGNED
      skipsWrite += FROM_LSU && (onTrigger.HIT || pmpFault)
      skipsWrite += FROM_PREFETCH
      if(withZalrsc) skipsWrite += l1.ATOMIC && !(l1.LOAD || l1.EXECUTE) && scMiss
      if (withStoreBuffer) skipsWrite += wb.selfHazard || !FROM_WB && wb.hit; if (vectorEngine) skipsWrite += vengine.FROM_ENGINE && !vengine.io.accept || engineOverlap

      l1.ABORD := abords.orR
      l1.SKIP_WRITE := skipsWrite.orR

      if(flusher != null) when(l1.SEL && l1.FLUSH && (l1.FLUSH_HIT || l1.HAZARD || l1.FLUSH_HAZARD)){
        flusher.cmdCounter := l1.MIXED_ADDRESS(log2Up(l1.LINE_BYTES), log2Up(l1.SETS) bits).resized
      }

      // Handle store buffer retry
      if(withStoreBuffer) when(l1.SEL && FROM_WB && !elp.isFreezed() && !wb.selfHazard){
        when(traps.l1Failed) { // Seems like the L1 cache had a miss
          storeBuffer.ops.popPtr := storeBuffer.ops.freePtr
          when(!l1.HAZARD) {
            storeBuffer.waitL1.capture(down) // Seems like we need to wait on the L1 refill
          }
        } otherwise { // All went well :D
          storeBuffer.ops.freePtr := storeBuffer.ops.freePtr + 1
          for (slot <- storeBuffer.slots) when(slot.ptr === storeBuffer.ops.freePtr) {
            slot.valid := False
          }
        }
      }

      // Feed L1 load data to the dBusAccess (to the MMU page walker)
      val access = dbusAccesses.nonEmpty generate new Area {
        assert(dbusAccesses.size == 1)
        val rsp = dbusAccesses.head.rsp
        rsp.valid    := l1.SEL && FROM_ACCESS && !elp.isFreezed()
        rsp.data     := loadData.RESULT.resized // loadData.RESULT instead of l1.READ_DATA (because it rv32fd)
        rsp.error    := l1.FAULT || pmpFault
        rsp.redo     := traps.l1Failed
        rsp.waitSlot := 0
        rsp.waitAny  := False //TODO
        if(withStoreBuffer) when(wb.hit){
          rsp.redo := True
          onAddress0.access.sbWaiter setWhen(rsp.valid)
        }
        when(traps.pmaFault){
          rsp.error := True
          rsp.redo := False
        }
        when(rsp.fire && rsp.redo) {
          onAddress0.access.waiter.capture(down)
        }
      }

      val hartRegulation = new L1Waiter{
        host[DispatchPlugin].haltDispatchWhen(valid)
        when(isValid && SEL && !FROM_PREFETCH && !onPma.IO && !FENCE && withStoreBuffer.mux(l1.LOAD || l1.EXECUTE, True) && (l1.HAZARD || l1.MISS || l1.MISS_UNIQUE)){
          capture(down)
        }
        events.foreach(_.waiting setWhen(valid))
      }

      // Drive the commitProbe bus
      val commitProbeReq = down.isFiring && SEL && FROM_LSU && (l1.LOAD || l1.EXECUTE || l1.STORE) && !l1.PREFETCH && !l1.ATOMIC  && !l1.FLUSH && !l1.CLEAN && !l1.INVALID
      val commitProbeToken = RegNextWhen(lsuTrap, commitProbeReq) init(False) // Avoid to spam on consecutive failure
      commitProbe.valid := (if (vectorCheck) commitProbeReq && !commitProbeToken && !(VECTOR && apply(vector.ELEMENT).check.enable) else commitProbeReq && !commitProbeToken)
      commitProbe.address := l1.MIXED_ADDRESS
      commitProbe.load := l1.LOAD || l1.EXECUTE
      commitProbe.store := l1.STORE
      commitProbe.trap := lsuTrap
      commitProbe.miss := (l1.MISS || l1.MISS_UNIQUE || l1.HAZARD) && !MMU_FAILURE && !GUEST_MMU_FAILURE && withStoreBuffer.mux(!(l1.STORE && wb.hit), True) //We threat most L1 failure as a miss (pessimistic)
      commitProbe.io := onPma.IO
      commitProbe.prefetchFailed := FROM_PREFETCH
      commitProbe.pc := Global.PC; if (vectorProbe) commitProbe.vector := VECTOR
    }

    // Drive the write back interface
    val onWb = new elp.Execute(wbAt){
      iwb.valid := (if (withVector) SEL && !FLOAT && !VECTOR else SEL && !FLOAT)
      iwb.payload := onCtrl.loadData.RESULT.resized

      if (withZalrsc) when(l1.ATOMIC && !(l1.LOAD || l1.EXECUTE)) {
        iwb.payload(0) := onCtrl.SC_MISS
        iwb.payload(7 downto 1) := 0  // other bits set to 0 by using `LoadSpec(8, ...)` for the instruction
      }

      fpwb.foreach{p =>
        p.valid := SEL && FLOAT
        p.payload := onCtrl.loadData.RESULT.resized
        if(Riscv.RVD) when(SIZE === 2) {
          p.payload(Riscv.FLEN - 1 downto 32).setAll()
        }
        if(Riscv.RVZfh) when (SIZE === 1) {
          p.payload(Riscv.FLEN - 1 downto 16).setAll()
        }
        if(Riscv.RVQ) when (SIZE === 3) {
          p.payload(Riscv.FLEN - 1 downto 64).setAll()
        }
      }

      val storeFire      = if (vectorCheck) down.isFiring && AguPlugin.SEL && l1.STORE && !onPma.IO && !FROM_PREFETCH && !(VECTOR && apply(vector.ELEMENT).check.enable) else down.isFiring && AguPlugin.SEL && l1.STORE && !onPma.IO && !FROM_PREFETCH
      val storeBroadcast = down.isReady && l1.SEL && l1.STORE && !l1.ABORD && !l1.SKIP_WRITE && !l1.MISS && !l1.MISS_UNIQUE && !l1.HAZARD
    }

    if(withStoreBuffer) storeBuffer.ops.pip.build()

    // An L1 word wider than LSLEN may cross a PMP granule boundary: check its upper half too, with the same
    // classification and response stage. Only accesses wider than LSLEN use the result.
    val pmpUpper = wideAccess generate new Area {
      val spec = pmpPortParameter match {
        case p: PmpPortParameter => p
        case _ => SpinalError("L1 words wider than LSLEN need a pipelined PMP port specification")
      }
      require(isPow2(cachedBits) && cachedBits == 2 * LSLEN.get, "wide L1 words must be twice LSLEN")
      val address = new elp.Execute(spec.napotMatchAt min spec.torCmpAt) {
        val UPPER = insert(stpk.TRANSLATED | U(LSLEN.get / 8, widthOf(stpk.TRANSLATED) bits))
      }
      val port = ps.createPmpPort(
        nodes = List.tabulate(ctrlAt+1)(elp.execute(_).down),
        physicalAddress = address.UPPER,
        forceCheck = _(FROM_ACCESS),
        read = e => e(l1.LOAD) || (e(l1.EXECUTE) && e(l1.GUEST)),
        write = _(l1.STORE),
        execute = e => e(l1.EXECUTE) && e(l1.GUEST),
        portSpec = pmpPortParameter,
        storageSpec = null
      )
      val result = new elp.Execute(ctrlAt) {
        val wide = l1.SIZE > log2Up(LSLEN.get / 8)
        PMP_UPPER_FAULT := wide && apply(port.ACCESS_FAULT)
        // Only aligned vector beats are wider than LSLEN, and they never reach the IO bus
        val lsuWide = isValid && l1.SEL && FROM_LSU && wide
        assert(!(lsuWide && (if (withVector && vectorBeat) !(VECTOR && apply(vector.ELEMENT).beats.enable) else True)), "L1 access wider than LSLEN that is not a vector beat")
        assert(!(lsuWide && l1.MIXED_ADDRESS(log2Up(cachedBits / 8) - 1 downto 0) =/= 0), "misaligned wide L1 access")
        assert(!(onCtrl.io.doIt && wide), "wide L1 word on the IO path")
        // Event signals for simulation monitors: an attempt, with upper-half bytes, rejected by PMP or by the PMA
        val fire = lsuWide && !elp.isFreezed()
        val upperBytes = fire && apply(l1.MASK)(cachedBits / 8 - 1 downto LSLEN.get / 8).orR
        val upperDenied = fire && apply(port.ACCESS_FAULT)
        val ioDenied = fire && apply(onPma.CACHED_RSP).fault
      }
    }

    // Results of committed vector transfers: a failed access retries after its refill or the store-buffer drain
    val engineCtrl = vectorEngine generate new elp.Execute(ctrlAt) {
      val io = vengine.io
      val sel = l1.SEL && vengine.FROM_ENGINE
      val sbHit = if (withStoreBuffer) onCtrl.wb.hit else False
      io.rsp.valid := sel && !elp.isFreezed()
      io.rsp.tag := vengine.TAG
      io.rsp.ok := !l1.HAZARD && !l1.MISS && !l1.MISS_UNIQUE && !sbHit
      io.rsp.storeBufferHit := sbHit
      io.rsp.error := l1.FAULT || onCtrl.pmpFault || onPma.CACHED_RSP.fault
      io.rsp.data := l1.READ_DATA
      val accepted = io.rsp.valid && io.accept
      when(accepted && !io.rsp.ok) {
        onAddress0.engine.waiter.capture(down)
        if (withStoreBuffer) when(sbHit) { onAddress0.engine.req.sbWaiter := True }
      }
      when(sel) { l1.WRITE_DATA := vengine.DATA }
      io.storeBuffer.push := (if (withStoreBuffer) storeBuffer.push.valid else False)
      io.storeBuffer.free := (if (withStoreBuffer) l1.SEL && FROM_WB && !elp.isFreezed() && !onCtrl.wb.selfHazard && !onCtrl.traps.l1Failed else False)
      io.storeBuffer.empty := (if (withStoreBuffer) storeBuffer.empty else True)
      io.storeBuffer.occupancy := (if (withStoreBuffer) storeBuffer.ops.occupancy.resized else U(0))
      io.scalar.address := l1.PHYSICAL_ADDRESS
      io.scalar.retry := onCtrl.engineOverlap && !elp.isFreezed()

      // A committed store into the reserved word clears the reservation, as a scalar store does
      if (withZalrsc) when(accepted && l1.STORE && vengine.hitsReservation(onCtrl.lrsc.address, l1.PHYSICAL_ADDRESS, l1.MASK)) {
        onCtrl.lrsc.reserved := False
      }

      // The check reports the physical range it translated
      val check = vector.port.get.rsp.check
      check.physical := l1.PHYSICAL_ADDRESS
      check.lastPhysical := apply(onAddress0.range.port.keys.TRANSLATED)
      check.refill := onCtrl.rangeResult.refill

      // Committed transfers train the prefetcher with their virtual address and instruction PC
      if (vectorProbe) when(accepted) {
        commitProbe.valid := True
        commitProbe.address := io.virtual.resized
        commitProbe.load := !l1.STORE
        commitProbe.store := l1.STORE
        commitProbe.trap := False
        commitProbe.miss := l1.MISS || l1.MISS_UNIQUE || l1.HAZARD
        commitProbe.io := False
        commitProbe.prefetchFailed := False
        commitProbe.pc := io.pc
        commitProbe.vector := True
      }
    }
    buildBefore.release()
  }


  // Generate the PMA (Physical Memory access) checkers
  // - One for the accesses which can go to the L1
  // - One for the access which can go to the IO bus
  // If an access could go to both, then L1 win.
  val ioRegions = Handle[ArrayBuffer[PmaRegion]]()
  val pmaBuilder = during build new Area{
    val l1Regions = ArrayBuffer[PmaRegion]()
    for(r <- host[LsuL1Service].regions if r.isMain){
      r.transfers match {
        case t: M2sTransfers if t.get.contains(LsuL1.LINE_BYTES) && (t.putFull.contains(LsuL1.LINE_BYTES) || t.putFull.none) =>
          l1Regions += r
        case t: M2sTransfers if t.withBCE =>
          l1Regions += r
        case t: M2sTransfers => {
          println(t)
          ???
        }
      }
    }
    val l1 = new PmaLogic(logic.onPma.cached, l1Regions)
    val io = new PmaLogic(logic.onPma.io, ioRegions)
    if (vectorCheck) {
      for (r <- l1Regions) {
        require(r.mapping.lowerBound % 4096 == 0 && (r.mapping.highestBound + 1) % 4096 == 0,
          "vector range checks require page-aligned cacheable regions")
      }
      new PmaLogic(logic.onAddress0.range.pma.port, l1Regions)
    }
  }
}
