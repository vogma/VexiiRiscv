package vexiiriscv.execute.vector

import spinal.core._
import spinal.core.sim._
import spinal.lib._
import spinal.lib.misc.pipeline._
import spinal.lib.misc.plugin.FiberPlugin
import vexiiriscv.fetch.InitService
import vexiiriscv.Global
import vexiiriscv.decode.{Decode, DecoderService}
import vexiiriscv.execute._
import vexiiriscv.execute.lsu.LsuPlugin
import vexiiriscv.misc.{InflightService, PrivilegedPlugin, TrapPlugin, TrapReason, TrapService}
import vexiiriscv.regfile.RegfileService
import vexiiriscv.riscv.Riscv._
import vexiiriscv.riscv._
import vexiiriscv.schedule.{DispatchPlugin, ReschedulePlugin}

// EMUL class of a register operand, checked for group alignment at E0
object VectorEmul {
  val NONE = 0 // scalar, single register or no operand
  val L = 1    // EMUL = LMUL
  val L2 = 2   // EMUL = LMUL / 2
  val L4 = 3   // EMUL = LMUL / 4
  val N = 4    // EMUL = NREG of vmv<nr>r.v
  val W = 5    // EMUL = 2 * LMUL
  val INDEX16 = 6 // EEW 16 gather indices
  val L8 = 7   // EMUL = LMUL / 8
  def width = 3
}

// Allowed overlap of vd with a source, checked at E0
object VectorOverlap {
  val ANY = 0
  val WIDEN = 1 // a smaller vs2 group overlaps vd only in its highest part; a fractional one not at all
  val BASE = 2  // a smaller vd (mask or narrowing) overlaps the source group only at its base
  val DISJOINT = 3 // no destination register may overlap the source
  def width = 2
}

// SEW range of an instruction, checked at E0
object VectorRange {
  val ANY = 0
  val EXT2 = 1 // SEW >= 16; the source EMUL is always legal for a legal vtype
  val EXT4 = 2 // SEW >= 32
  val WIDE = 3 // SEW <= ELEN / 2 and LMUL <= 4
  val WIDE_SCALAR = 4 // SEW <= ELEN / 2 for a single 2 * SEW element, whatever LMUL
  val NO64 = 5 // SEW < 64 (norm:Zve64_eew64_nsupport_vmulh, norm:Zve64_eew64_nsupport_vsmul)
  val EXT8 = 6 // SEW = 64
  def width = 3
}

case class VectorMemoryDescriptor(indexWidth : Int, split : Boolean = false, beat : Boolean = false, wordBytes : Int = 8, withCheck : Boolean = false,
                                  withSegment : Boolean = false) extends Bundle {
  val index = UInt(indexWidth bits)
  val field = UInt(3 bits)
  val last, access = Bool()
  val check = withCheck generate new Bundle { val enable, verified = Bool() }
  val half = split generate Bool() // upper word of an 8-byte element
  val beats = beat generate new Bundle {
    val enable = Bool() // a chunk of whole elements in one VRF word and one aligned LSU word
    val mask = Bits(wordBytes bits) // the chunk's active bytes in the VRF word
    val rotate = UInt(log2Up(wordBytes) bits) // VRF byte (q + rotate) mod wordBytes goes to memory lane q
  }
  val segment = withSegment generate new Bundle {
    val enable = Bool() // a word of a segment load, or its closing micro-op without access
    val word = UInt(5 bits) // memory word from the aligned base
  }
}

/**
 * Vector instructions on one lane layer. Each one waits until every older instruction left the pipeline, is checked
 * against vtype/vstart at E0 and then does all its work there; vset* complete in that cycle.
 * Loads and stores instead issue one LSU micro-op per field of each active element and complete with the last one.
 * withMemory = false leaves the LSU element port to another sequencer. ELEN 64 adds SEW 64 and the EEW-64 memory forms;
 * with a 32-bit LSU each 8-byte element then takes two micro-ops, low word first.
 * queueDepth > 0 instead accepts arithmetic without a scalar result into a queue of that depth when it leaves E0;
 * it retires there and runs later. Every reader of its results waits until nothing is outstanding.
 * overlapIssue starts a queued beat command behind running ones when it reads no register they still write;
 * classOverlap also starts an ordinary beat command behind a multiply one, and the reverse.
 * noFence dispatches queued uops and vset* without waiting for older instructions to leave the pipeline.
 * trapAtE0 raises the illegal-instruction trap at E0, so a younger vector uop may follow one stage behind.
 * memoryOverlap starts a load or store behind outstanding queued arithmetic when none of them writes a register it
 * reads or writes and none still reads a register it writes; memory gets two read ports of its own.
 * memoryDecoupled commits a unit-stride load or store with a clean range check and hands it to the memory engine;
 * memory accesses, system instructions and synchronous vector instructions then wait at dispatch until the engine is idle.
 * scalarCompare lets scalar loads and stores run beside the engine; one that touches a line of a pending transfer
 * retries, and scalar memory then waits at dispatch until the engine is idle.
 * beatGather runs vrgather.vv a destination word at a time. segmentBeats loads unmasked unit-stride segments as
 * aligned L1 words into a buffer and writes each field's VRF words from it; a closing micro-op waits for the writes.
 */
class VectorPlugin(val layer : LaneLayer, val dlen : Int = 64, var withMemory : Boolean = true, val elen : Int = 32,
                   val queueDepth : Int = 0, val beatSlides : Boolean = false, val beatCompress : Boolean = false,
                   val overlapIssue : Boolean = false, val noFence : Boolean = false, val trapAtE0 : Boolean = false,
                   val beatMul : Boolean = false,
                   val chaining : Boolean = false,
                   val classOverlap : Boolean = false,
                   val memoryOverlap : Boolean = false, val scalarUnfenced : Boolean = false, val memoryCheck : Boolean = false,
                   val memoryDecoupled : Boolean = false, val scalarCompare : Boolean = false,
                   val beatGather : Boolean = false, val segmentBeats : Boolean = false, val scalarSources : Boolean = false,
                   val loadWritePort : Boolean = false, val sharedReadPort : Boolean = false,
                   val asicOpt : Boolean = false, val vrfGated : Boolean = false, val vrfReadMux : String = "flat")
  extends FiberPlugin with InitService {
  require(elen == 32 || elen == 64)
  require(!beatCompress || beatSlides, "beat compress requires beat slides")
  require(queueDepth >= 0 && queueDepth <= 4)
  require(!(overlapIssue || noFence) || queueDepth > 0, "overlapIssue and noFence need the queue")
  require(!classOverlap || beatMul && overlapIssue, "classOverlap needs beatMul and overlapIssue")
  require(!memoryOverlap || overlapIssue, "memoryOverlap needs overlapIssue")
  require(!scalarUnfenced || queueDepth > 0 && noFence, "scalarUnfenced needs the queue and noFence")
  require(!memoryDecoupled || memoryCheck && memoryOverlap && withMemory, "memoryDecoupled needs memoryCheck and memoryOverlap")
  require(!scalarCompare || memoryDecoupled, "scalarCompare needs memoryDecoupled")
  require(!segmentBeats || withMemory && memoryOverlap, "segmentBeats needs memory and memoryOverlap")
  require(!scalarSources || memoryOverlap && scalarUnfenced && trapAtE0, "scalarSources needs memoryOverlap, scalarUnfenced and trapAtE0")
  require(!loadWritePort || memoryDecoupled, "loadWritePort needs memoryDecoupled")
  require(!sharedReadPort || memoryOverlap && withMemory, "sharedReadPort needs memoryOverlap and memory")
  // Ports 0 to 2 serve the units. Store data, indices and scalar sources have ports 3, 4 and 5, or share port 3.
  def vrfReadPorts = if (sharedReadPort) 4 else if (scalarSources) 6 else if (memoryOverlap) 5 else 3
  override def initHold(): Bool = regFile.vrf.io.initHold

  // Initialization must be available before the trap controller finishes building.
  val regFile = during build new Area {
    val vrf = new VectorRegFile(VectorRegFileParam(vlen = host[VectorCsrService].vlen, dlen = dlen, readPorts = vrfReadPorts,
      loadWritePort = loadWritePort, clockGating = asicOpt || vrfGated, readMux = vrfReadMux))
  }

  val SEL = Payload(Bool())
  val VECTOR = Payload(Bool()) // Decode stage, illegal while mstatus.VS is Off
  val VSET = Payload(Bool())
  val VSET_IMM = Payload(Bool()) // vsetivli: AVL from uimm, vtype from zimm10
  val VSET_REG = Payload(Bool()) // vsetvl: vtype from rs2
  val ARITH, SCALAR_OPERAND, IMMEDIATE, SIGNED, SATURATE, MASK_DATA = Payload(Bool())
  val ELEMENT, SIGNED_VS1, NEGATE = Payload(Bool()) // element unit; vs1 or scalar signed; product subtracted
  val ELEMENT_OP = Payload(UInt(VectorElementOp.width bits))
  val BEAT_MUL = beatMul generate Payload(Bool())
  val SHAPE = Payload(UInt(VectorShape.width bits))
  val ALU_OP = Payload(UInt(VectorAluOp.width bits))
  val RESULT = Payload(Bits(XLEN bits))

  // E0 legality checks, each enabled per uop
  val CHECK_VILL = Payload(Bool())
  val CHECK_VSTART = Payload(Bool())
  val EMUL_VD, EMUL_VS1, EMUL_VS2 = Payload(UInt(VectorEmul.width bits)) // register group aligned to its EMUL
  val MASK_NOT_V0 = Payload(Bool()) // vm = 0 with vd = v0 is reserved
  val OVERLAP_VS1, OVERLAP_VS2 = Payload(UInt(VectorOverlap.width bits))
  val RANGE = Payload(UInt(VectorRange.width bits))
  val MEM = Payload(Bool()) // Element micro-op through the shared LSU
  val UNSIGNED_IMMEDIATE = Payload(Bool()) // shift and clip amounts are zero-extended (norm:vsll_vsrl_vsra_shamt)
  val BEAT_COMPRESS = Payload(Bool()) // vcompress.vm in the beat unit

  // The lane's port reads for the dispatched uop; a walk starts only while none is dispatched and the lane runs
  val strideShare = during build new Area { if (withMemory && asicOpt) {
    val lane = layer.lane.asInstanceOf[ExecuteLanePlugin]
    val read = logic.strideRead
    val port = lane.rfStageables.keys.zip(lane.logic.rf.reads).collectFirst {
      case (spec, r) if spec.rf == IntRegFile && spec.access == RS1 => r.port
    }.get
    when(read.valid) {
      port.valid := True
      port.address := read.address
    }
    read.data := port.data
    assert(!(read.valid && (lane.ctrl(lane.rfReadAt).isValid || lane.eupp.isFreezed())), "vector stride read collided with a lane read")
  }}

  val logic = during setup new Area {
    val elp = layer.lane
    val ifp = host.find[IntFormatPlugin](_.lane == elp)
    val dp = host[DispatchPlugin]
    val ds = host[DecoderService]
    val sp = host[ReschedulePlugin]
    val ts = host[TrapService]
    val vcs = host[VectorCsrService]
    val lsu = host[LsuPlugin]
    val ioRetainer = retains(elp.uopLock, ifp.elaborationLock, dp.elaborationLock, ds.elaborationLock, sp.elaborationLock, ts.trapLock)
    val lsuRetainer = withMemory generate retains(lsu.vectorLsuLock)
    val irf = host.find[RegfileService](_.rfSpec == IntRegFile)
    val rfRetainer = withMemory generate retains(irf.elaborationLock)
    val buildBefore = retains(elp.pipelineLock)
    awaitBuild()
    val lsuPort = withMemory generate lsu.newVectorLsuPort()
    val enginePort = memoryDecoupled generate lsu.newVectorEnginePort()
    if (withMemory) lsuRetainer.release()
    // asicOpt reads the stride and base on lane 0's integer rs1 port, in the cycles a walk starts and nothing dispatches
    val strideRead = withMemory generate (if (asicOpt) vexiiriscv.regfile.RegFileRead(irf.asInstanceOf[vexiiriscv.regfile.RegFilePlugin].rfpp, false)
      else irf.newRead(false))
    if (withMemory) rfRetainer.release()

    val checks = List(VSET, VSET_IMM, VSET_REG, CHECK_VILL, CHECK_VSTART, MASK_NOT_V0, MEM,
      ARITH, SCALAR_OPERAND, IMMEDIATE, SIGNED, SATURATE, MASK_DATA, ELEMENT, SIGNED_VS1, NEGATE)
    elp.setDecodingDefault(SEL, False)
    elp.setDecodingDefault(ALU_OP, U(VectorAluOp.ADD, VectorAluOp.width bits))
    elp.setDecodingDefault(SHAPE, U(VectorShape.SINGLE, VectorShape.width bits))
    elp.setDecodingDefault(ELEMENT_OP, U(VectorElementOp.MUL, VectorElementOp.width bits))
    if (beatMul) elp.setDecodingDefault(BEAT_MUL, False)
    for (key <- List(OVERLAP_VS1, OVERLAP_VS2)) elp.setDecodingDefault(key, U(VectorOverlap.ANY, VectorOverlap.width bits))
    elp.setDecodingDefault(RANGE, U(VectorRange.ANY, VectorRange.width bits))
    for (key <- List(EMUL_VD, EMUL_VS1, EMUL_VS2)) elp.setDecodingDefault(key, U(VectorEmul.NONE, VectorEmul.width bits))
    for (key <- checks) elp.setDecodingDefault(key, False)
    ds.addMicroOpDecodingDefault(VECTOR, False)
    if (elen == 64 || beatSlides) elp.setDecodingDefault(UNSIGNED_IMMEDIATE, False)
    if (beatCompress) elp.setDecodingDefault(BEAT_COMPRESS, False)
    val shiftNames = Set("vsll", "vsrl", "vsra", "vssrl", "vssra", "vnsrl", "vnsra", "vnclipu", "vnclip")

    val wb = ifp.access(1)
    val trapStage = if (trapAtE0) 0 else 1
    // With noFence, queued arithmetic and vset* omit the older-uop fence; scalarUnfenced also exempts scalar results
    val synchronous = Set[MicroOp](Rvv.all("vmv.x.s"), Rvv.all("vcpop.m"), Rvv.all("vfirst.m"))
    val addedOps = scala.collection.mutable.LinkedHashSet[MicroOp]()
    def add(op : MicroOp, decodings : (Payload[_ <: BaseType], Any)*) : UopLayerSpec = {
      addedOps += op
      val spec = layer.add(op)
      spec.addDecoding(SEL -> True)
      spec.addDecoding(decodings)
      ds.addMicroOpDecoding(op, VECTOR, True)
      if (!noFence || synchronous(op) && !scalarUnfenced) dp.fenceOlder(op)
      spec.mayFlushUpTo(trapStage)
      spec.dontFlushFrom(0)
      op.resources.foreach {
        case RfResource(IntRegFile, rs : RfRead) => spec.addRsSpec(rs, 0)
        case _ =>
      }
      if (op.resources.contains(IntRegFile -> RD)) ifp.addMicroOp(wb, spec) else spec.setCompletion(1)
      spec
    }

    add(Rvv.VSETVLI, VSET -> True)
    add(Rvv.VSETIVLI, VSET -> True, VSET_IMM -> True)
    add(Rvv.VSETVL, VSET -> True, VSET_REG -> True)

    def emul(cls : Int) = U(cls, VectorEmul.width bits)
    def shape(s : Int) = U(s, VectorShape.width bits)
    def alu(op : Int) = U(op, VectorAluOp.width bits)
    // Single-width forms: name, ALU operation, saturating, signed; the vvm/vxm/vim forms take v0 as carry or select
    val single = Seq(
      ("vadd", VectorAluOp.ADD, false, false), ("vsub", VectorAluOp.SUB, false, false), ("vrsub", VectorAluOp.RSUB, false, false),
      ("vand", VectorAluOp.AND, false, false), ("vor", VectorAluOp.OR, false, false), ("vxor", VectorAluOp.XOR, false, false),
      ("vmv.v", VectorAluOp.MOVE, false, false),
      ("vsaddu", VectorAluOp.ADD, true, false), ("vsadd", VectorAluOp.ADD, true, true),
      ("vssubu", VectorAluOp.SUB, true, false), ("vssub", VectorAluOp.SUB, true, true),
      ("vminu", VectorAluOp.MIN, false, false), ("vmin", VectorAluOp.MIN, false, true),
      ("vmaxu", VectorAluOp.MAX, false, false), ("vmax", VectorAluOp.MAX, false, true),
      ("vsll", VectorAluOp.SLL, false, false), ("vsrl", VectorAluOp.SRL, false, false), ("vsra", VectorAluOp.SRL, false, true),
      ("vadc", VectorAluOp.ADD, false, false), ("vsbc", VectorAluOp.SUB, false, false), ("vmerge", VectorAluOp.MERGE, false, false),
      ("vaaddu", VectorAluOp.AADD, false, false), ("vaadd", VectorAluOp.AADD, false, true),
      ("vasubu", VectorAluOp.ASUB, false, false), ("vasub", VectorAluOp.ASUB, false, true),
      ("vssrl", VectorAluOp.SSRL, false, false), ("vssra", VectorAluOp.SSRL, false, true))
    for ((name, op, saturate, signed) <- single; form <- Seq("vv", "vx", "vi", "vvm", "vxm", "vim")
         if Rvv.all.contains(s"$name.$form") || name == "vmv.v" && form.length == 2) {
      val mnemonic = if (name == "vmv.v") s"vmv.v.${form.last}" else s"$name.$form"
      val vector = form.startsWith("vv")
      val spec = add(Rvv.all(mnemonic), ARITH -> True, ALU_OP -> alu(op), SATURATE -> Bool(saturate), SIGNED -> Bool(signed),
        SCALAR_OPERAND -> Bool(!vector), IMMEDIATE -> Bool(form.startsWith("vi")), MASK_DATA -> Bool(form.length == 3),
        CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VD -> emul(VectorEmul.L),
        EMUL_VS1 -> emul(if (vector) VectorEmul.L else VectorEmul.NONE),
        EMUL_VS2 -> emul(if (name != "vmv.v") VectorEmul.L else VectorEmul.NONE), MASK_NOT_V0 -> Bool(name != "vmv.v"))
      if (elen == 64 && shiftNames(name) && form == "vi") spec.addDecoding(UNSIGNED_IMMEDIATE -> True)
    }
    // Extensions: vs2 at SEW / f and EMUL = LMUL / f (norm:vsext_vzext_vs_eew_emul)
    for (f <- (if (elen == 64) Seq(2, 4, 8) else Seq(2, 4)); signed <- Seq(false, true)) {
      val (s, cls, range) = f match {
        case 2 => (VectorShape.EXT2, VectorEmul.L2, VectorRange.EXT2)
        case 4 => (VectorShape.EXT4, VectorEmul.L4, VectorRange.EXT4)
        case 8 => (VectorShape.EXT8, VectorEmul.L8, VectorRange.EXT8)
      }
      add(Rvv.all(s"v${if (signed) "s" else "z"}ext.vf$f"), ARITH -> True, SHAPE -> shape(s), SIGNED -> Bool(signed),
        CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VD -> emul(VectorEmul.L), EMUL_VS2 -> emul(cls), MASK_NOT_V0 -> True,
        OVERLAP_VS2 -> U(VectorOverlap.WIDEN, VectorOverlap.width bits), RANGE -> U(range, VectorRange.width bits))
    }
    // Mask results: compares, then carry and borrow out with v0 as carry or borrow in for the vvm/vxm/vim forms
    def overlap(o : Int) = U(o, VectorOverlap.width bits)
    val compares = Seq(
      ("vmseq", VectorAluOp.SEQ, false), ("vmsne", VectorAluOp.SNE, false), ("vmsltu", VectorAluOp.SLT, false),
      ("vmslt", VectorAluOp.SLT, true), ("vmsleu", VectorAluOp.SLE, false), ("vmsle", VectorAluOp.SLE, true),
      ("vmsgtu", VectorAluOp.SGT, false), ("vmsgt", VectorAluOp.SGT, true),
      ("vmadc", VectorAluOp.ADD, false), ("vmsbc", VectorAluOp.SUB, false))
    for ((name, op, signed) <- compares; form <- Seq("vv", "vx", "vi", "vvm", "vxm", "vim") if Rvv.all.contains(s"$name.$form")) {
      val vector = form.startsWith("vv")
      add(Rvv.all(s"$name.$form"), ARITH -> True, SHAPE -> shape(VectorShape.MASK_DST), ALU_OP -> alu(op), SIGNED -> Bool(signed),
        SCALAR_OPERAND -> Bool(!vector), IMMEDIATE -> Bool(form.startsWith("vi")), MASK_DATA -> Bool(form.length == 3),
        CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VS1 -> emul(if (vector) VectorEmul.L else VectorEmul.NONE),
        EMUL_VS2 -> emul(VectorEmul.L), OVERLAP_VS2 -> overlap(VectorOverlap.BASE),
        OVERLAP_VS1 -> overlap(if (vector) VectorOverlap.BASE else VectorOverlap.ANY))
    }
    // Mask logicals: single registers whatever LMUL, unmasked by encoding (norm:vmask_maskreg_def)
    val logicals = Seq(("vmand", VectorAluOp.AND), ("vmnand", VectorAluOp.NAND), ("vmandn", VectorAluOp.ANDN),
      ("vmxor", VectorAluOp.XOR), ("vmor", VectorAluOp.OR), ("vmnor", VectorAluOp.NOR), ("vmorn", VectorAluOp.ORN),
      ("vmxnor", VectorAluOp.XNOR))
    for ((name, op) <- logicals)
      add(Rvv.all(s"$name.mm"), ARITH -> True, SHAPE -> shape(VectorShape.MASK_MM), ALU_OP -> alu(op), CHECK_VILL -> True, CHECK_VSTART -> True)
    // Whole-register moves ignore vtype except vill (norm:vmv-nr-r_op); vid.v reads no register
    for ((_, op) <- Rvv.VMVR)
      add(op, ARITH -> True, SHAPE -> shape(VectorShape.WHOLE), CHECK_VILL -> True, CHECK_VSTART -> True,
        EMUL_VD -> emul(VectorEmul.N), EMUL_VS2 -> emul(VectorEmul.N))
    add(Rvv.all("vid.v"), ARITH -> True, ALU_OP -> alu(VectorAluOp.INDEX), CHECK_VILL -> True, CHECK_VSTART -> True,
      EMUL_VD -> emul(VectorEmul.L), MASK_NOT_V0 -> True)
    // Widening add/subtract: vd at 2 * SEW, vs2 at SEW or, for the .w forms, at 2 * SEW (norm:vwaddu_vwadd_vwsubu_vwsub_op)
    for ((name, op, signed) <- Seq(("vwaddu", VectorAluOp.ADD, false), ("vwadd", VectorAluOp.ADD, true),
         ("vwsubu", VectorAluOp.SUB, false), ("vwsub", VectorAluOp.SUB, true)); form <- Seq("vv", "vx", "wv", "wx")) {
      val vector = form.endsWith("v")
      val wideVs2 = form.startsWith("w")
      add(Rvv.all(s"$name.$form"), ARITH -> True, SHAPE -> shape(if (wideVs2) VectorShape.WIDE_WV else VectorShape.WIDE_VV),
        ALU_OP -> alu(op), SIGNED -> Bool(signed), SCALAR_OPERAND -> Bool(!vector), CHECK_VILL -> True, CHECK_VSTART -> True,
        EMUL_VD -> emul(VectorEmul.W), EMUL_VS1 -> emul(if (vector) VectorEmul.L else VectorEmul.NONE),
        EMUL_VS2 -> emul(if (wideVs2) VectorEmul.W else VectorEmul.L), MASK_NOT_V0 -> True,
        OVERLAP_VS2 -> overlap(if (wideVs2) VectorOverlap.ANY else VectorOverlap.WIDEN),
        OVERLAP_VS1 -> overlap(if (vector) VectorOverlap.WIDEN else VectorOverlap.ANY), RANGE -> U(VectorRange.WIDE, VectorRange.width bits))
    }
    // Narrowing shifts and clips: vs2 at 2 * SEW, shifted right by the low lg2(2 * SEW) bits of vs1, rs1 or uimm
    for ((name, op, signed, saturate) <- Seq(("vnsrl", VectorAluOp.SRL, false, false), ("vnsra", VectorAluOp.SRL, true, false),
         ("vnclipu", VectorAluOp.SSRL, false, true), ("vnclip", VectorAluOp.SSRL, true, true)); form <- Seq("wv", "wx", "wi")) {
      val vector = form == "wv"
      val spec = add(Rvv.all(s"$name.$form"), ARITH -> True, SHAPE -> shape(VectorShape.NARROW), ALU_OP -> alu(op),
        SIGNED -> Bool(signed), SATURATE -> Bool(saturate), SCALAR_OPERAND -> Bool(!vector), IMMEDIATE -> Bool(form == "wi"),
        CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VD -> emul(VectorEmul.L),
        EMUL_VS1 -> emul(if (vector) VectorEmul.L else VectorEmul.NONE), EMUL_VS2 -> emul(VectorEmul.W), MASK_NOT_V0 -> True,
        OVERLAP_VS2 -> overlap(VectorOverlap.BASE), RANGE -> U(VectorRange.WIDE, VectorRange.width bits))
      if (elen == 64 && form == "wi") spec.addDecoding(UNSIGNED_IMMEDIATE -> True)
    }
    // Element arithmetic: name, operation, vs2 signed, vs1 or scalar signed, product subtracted
    val elementOps = Seq(
      ("vmul", VectorElementOp.MUL, false, false, false), ("vmulh", VectorElementOp.MULH, true, true, false),
      ("vmulhu", VectorElementOp.MULH, false, false, false), ("vmulhsu", VectorElementOp.MULH, true, false, false),
      ("vmacc", VectorElementOp.MACC, false, false, false), ("vnmsac", VectorElementOp.MACC, false, false, true),
      ("vmadd", VectorElementOp.MADD, false, false, false), ("vnmsub", VectorElementOp.MADD, false, false, true),
      ("vwmul", VectorElementOp.WMUL, true, true, false), ("vwmulu", VectorElementOp.WMUL, false, false, false),
      ("vwmulsu", VectorElementOp.WMUL, true, false, false), ("vwmacc", VectorElementOp.WMACC, true, true, false),
      ("vwmaccu", VectorElementOp.WMACC, false, false, false), ("vwmaccsu", VectorElementOp.WMACC, false, true, false),
      ("vwmaccus", VectorElementOp.WMACC, true, false, false), ("vsmul", VectorElementOp.SMUL, true, true, false),
      ("vdiv", VectorElementOp.DIV, true, true, false), ("vdivu", VectorElementOp.DIV, false, false, false),
      ("vrem", VectorElementOp.REM, true, true, false), ("vremu", VectorElementOp.REM, false, false, false))
    for ((name, op, signed, signedVs1, negate) <- elementOps; form <- Seq("vv", "vx") if Rvv.all.contains(s"$name.$form")) {
      val vector = form == "vv"
      val wide = op == VectorElementOp.WMUL || op == VectorElementOp.WMACC
      val beat = beatMul && op <= VectorElementOp.SMUL
      val spec = add(Rvv.all(s"$name.$form"), ELEMENT -> Bool(!beat), ELEMENT_OP -> U(op, VectorElementOp.width bits), SIGNED -> Bool(signed),
        SIGNED_VS1 -> Bool(signedVs1), NEGATE -> Bool(negate), SCALAR_OPERAND -> Bool(!vector),
        CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VD -> emul(if (wide) VectorEmul.W else VectorEmul.L),
        EMUL_VS1 -> emul(if (vector) VectorEmul.L else VectorEmul.NONE), EMUL_VS2 -> emul(VectorEmul.L), MASK_NOT_V0 -> True,
        OVERLAP_VS2 -> overlap(if (wide) VectorOverlap.WIDEN else VectorOverlap.ANY),
        OVERLAP_VS1 -> overlap(if (wide && vector) VectorOverlap.WIDEN else VectorOverlap.ANY),
        RANGE -> U(if (wide) VectorRange.WIDE else if (elen == 64 && (op == VectorElementOp.MULH || op == VectorElementOp.SMUL))
          VectorRange.NO64 else VectorRange.ANY, VectorRange.width bits))
      if (beat) spec.addDecoding(ARITH -> True, BEAT_MUL -> True,
        SHAPE -> U(if (wide) VectorShape.WIDE_VV else VectorShape.SINGLE, VectorShape.width bits),
        ALU_OP -> U(VectorAluOp.ADD, VectorAluOp.width bits))
    }
    // Reductions into element 0 of vd: only vs2 is a group; vd = v0 is legal when masked (norm:vreduction_vd_overlap_vs)
    for ((name, op, signed) <- Seq(("vredsum", VectorAluOp.ADD, false), ("vredand", VectorAluOp.AND, false),
         ("vredor", VectorAluOp.OR, false), ("vredxor", VectorAluOp.XOR, false), ("vredminu", VectorAluOp.MIN, false),
         ("vredmin", VectorAluOp.MIN, true), ("vredmaxu", VectorAluOp.MAX, false), ("vredmax", VectorAluOp.MAX, true),
         ("vwredsumu", VectorAluOp.ADD, false), ("vwredsum", VectorAluOp.ADD, true))) {
      val wide = name.startsWith("vw")
      add(Rvv.all(s"$name.vs"), ARITH -> True, SHAPE -> shape(if (wide) VectorShape.WREDUCE else VectorShape.REDUCE),
        ALU_OP -> alu(op), SIGNED -> Bool(signed), CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VS2 -> emul(VectorEmul.L),
        RANGE -> U(if (wide) VectorRange.WIDE_SCALAR else VectorRange.ANY, VectorRange.width bits))
    }
    // Mask prefix results are single registers; iota writes an LMUL group (norm:viota_vreg_constr)
    for ((name, op) <- Seq(("vmsbf", VectorAluOp.MSBF), ("vmsif", VectorAluOp.MSIF), ("vmsof", VectorAluOp.MSOF)))
      add(Rvv.all(s"$name.m"), ARITH -> True, SHAPE -> shape(VectorShape.MASK_MM), ALU_OP -> alu(op),
        CHECK_VILL -> True, CHECK_VSTART -> True, MASK_NOT_V0 -> True, OVERLAP_VS2 -> overlap(VectorOverlap.DISJOINT))
    for ((name, op) <- Seq(("vcpop", VectorElementOp.CPOP), ("vfirst", VectorElementOp.FIRST), ("viota", VectorElementOp.IOTA))) {
      val iota = op == VectorElementOp.IOTA
      add(Rvv.all(s"$name.m"), ELEMENT -> True, ELEMENT_OP -> U(op, VectorElementOp.width bits),
        CHECK_VILL -> True, CHECK_VSTART -> True, MASK_NOT_V0 -> Bool(iota),
        EMUL_VD -> emul(if (iota) VectorEmul.L else VectorEmul.NONE),
        OVERLAP_VS2 -> overlap(if (iota) VectorOverlap.DISJOINT else VectorOverlap.ANY))
    }
    // Permutes share element writes; only downward slides allow source/destination overlap.
    for ((name, op) <- Seq(("vslideup", VectorElementOp.SLIDEUP), ("vslidedown", VectorElementOp.SLIDEDOWN),
         ("vslide1up", VectorElementOp.SLIDE1UP), ("vslide1down", VectorElementOp.SLIDE1DOWN),
         ("vrgather", VectorElementOp.GATHER), ("vrgatherei16", VectorElementOp.GATHEREI16),
         ("vcompress", VectorElementOp.COMPRESS)); form <- Seq("vv", "vx", "vi", "vm") if Rvv.all.contains(s"$name.$form")) {
      val gather = name.startsWith("vrgather")
      val compress = name == "vcompress"
      val vector = form == "vv"
      val disjoint = gather || compress || name == "vslideup" || name == "vslide1up"
      // With beat slides, slides and scalar-index gathers run in the beat unit, immediates zero-extended
      val beat = beatSlides && (name.startsWith("vslide") || name == "vrgather" && !vector)
      val beatPack = beatCompress && compress
      val spec = add(Rvv.all(s"$name.$form"), ELEMENT -> Bool(!beat && !beatPack), ELEMENT_OP -> U(op, VectorElementOp.width bits),
        SCALAR_OPERAND -> Bool(!vector && !compress), IMMEDIATE -> Bool(form == "vi"),
        CHECK_VILL -> True, CHECK_VSTART -> True, EMUL_VD -> emul(VectorEmul.L), EMUL_VS2 -> emul(VectorEmul.L),
        EMUL_VS1 -> emul(if (name == "vrgatherei16") VectorEmul.INDEX16 else if (vector) VectorEmul.L else VectorEmul.NONE),
        MASK_NOT_V0 -> True, OVERLAP_VS2 -> overlap(if (disjoint) VectorOverlap.DISJOINT else VectorOverlap.ANY),
        OVERLAP_VS1 -> overlap(if (vector || compress) VectorOverlap.DISJOINT else VectorOverlap.ANY))
      if (beat) spec.addDecoding(ARITH -> True, SHAPE -> shape(if (gather) VectorShape.SPLAT else VectorShape.SLIDE),
        UNSIGNED_IMMEDIATE -> Bool(form == "vi"))
      // SINGLE shape and the ADD default keep the vs2 read; the beat unit passes the raw word on
      if (beatPack) spec.addDecoding(ARITH -> True, BEAT_COMPRESS -> True)
    }
    add(Rvv.all("vmv.x.s"), ARITH -> True, SHAPE -> shape(VectorShape.SCALAR_READ), CHECK_VILL -> True, CHECK_VSTART -> True)
    add(Rvv.all("vmv.s.x"), ARITH -> True, ALU_OP -> alu(VectorAluOp.MOVE),
      SCALAR_OPERAND -> True, SHAPE -> shape(VectorShape.SCALAR_WRITE), CHECK_VILL -> True, CHECK_VSTART -> True)

    // The LSU frontend owns these uops (completion, flushes, rs1); masked loads must not overwrite v0
    val memoryForms = VectorMemoryOps(elen, XLEN.get)
    val memoryOps = memoryForms.all
    if (withMemory) {
      for ((op, load) <- memoryOps) layer.add(op).addDecoding(SEL -> True, MEM -> True,
        CHECK_VILL -> Bool(!memoryForms.whole.exists(_._1 == op)), MASK_NOT_V0 -> Bool(load))
      dp.sequence(memoryOps.map(_._1))
    }

    ds.addIllegalCheck(ctrl => ctrl(VECTOR) && !vcs.vectorEnable)

    // The illegal-instruction trap is raised one stage after the checks, from a register, unless trapAtE0
    val age = elp.getExecuteAge(trapStage)
    val flushPort = sp.newFlushPort(age, laneAgeWidth = Execute.LANE_AGE_WIDTH, withUopId = true)
    val trapPort = ts.newTrap(age, Execute.LANE_AGE_WIDTH)

    // While the engine is busy, memory, system and synchronous vector instructions wait at dispatch. Vector arithmetic
    // dispatches only while the queue has room for it, so no E0 freeze can wait on the engine.
    val engineHolds = memoryDecoupled generate new Area {
      val busy, credit, scalarWait = Bool()
      val HELD, QUEUED, SCALAR = Payload(Bool())
      val vectorMemory = memoryOps.map(_._1).toSet
      val system = Set[MicroOp](Rvi.CSRRW, Rvi.CSRRS, Rvi.CSRRC, Rvi.CSRRWI, Rvi.CSRRSI, Rvi.CSRRCI, Rvi.ECALL, Rvi.EBREAK,
        Rvi.MRET, Rvi.SRET, Rvi.URET, Rvi.WFI, Rvi.FENCE_I, Rvi.SFENCE_VMA) ++ synchronous
      val queuedOps = addedOps.toSet -- Set[MicroOp](Rvv.VSETVLI, Rvv.VSETIVLI, Rvv.VSETVL)
      // The LSU shares its layer with the ALU and branches; only the ops it selects are scalar memory
      def decoded(op : MicroOp, key : Payload[Bool]) = lsu.layer.uops.get(op).exists(_.decodings.get(key).exists(_.value == 1))
      def scalarMemory(op : MicroOp) = !vectorMemory(op) && decoded(op, vexiiriscv.execute.lsu.AguPlugin.SEL)
      // Plain loads and stores, compared against pending transfers at the LSU; atomics, fences and cache operations still wait
      def plain(op : MicroOp) = { import vexiiriscv.execute.lsu.AguPlugin._
        scalarCompare && scalarMemory(op) && (decoded(op, LOAD) || decoded(op, STORE)) && !decoded(op, ATOMIC) && !decoded(op, CLEAN) && !decoded(op, INVALIDATE) }
      dp.holdDispatchOf(HELD, op => system(op) || scalarMemory(op) && !plain(op), busy)
      if (scalarCompare) dp.holdDispatchOf(SCALAR, op => plain(op), scalarWait)
      dp.holdDispatchOf(QUEUED, op => queuedOps(op), !credit)
    }
    ioRetainer.release()

    val vlen = vcs.vlen
    val vlWidth = vcs.vlWidth
    val vrf = regFile.vrf
    val arithmetic = new VectorArithmetic(vrf.p, XLEN, elen, beatSlides, beatCompress, overlapIssue, beatMul = beatMul, chaining = chaining,
      classOverlap = classOverlap, readsDrained = memoryOverlap, compact = asicOpt)
    val element = new VectorElementUnit(vrf.p, XLEN, elen, beatSlides, beatCompress, beatMul, beatGather)
    vrf.io.write := arithmetic.io.write
    when(element.io.busy) { vrf.io.write := element.io.write }
    // With a load write port, loads write there and never wait for a unit write
    if (loadWritePort) vrf.io.loadWrite.setIdle()
    val loadVrfWrite = if (loadWritePort) vrf.io.loadWrite else vrf.io.write
    arithmetic.io.v0 := vrf.io.v0
    element.io.v0 := vrf.io.v0
    for (i <- 0 until 3) {
      if (!chaining) arithmetic.io.reads(i).rsp := vrf.io.reads(i).rsp
      element.io.reads(i).rsp := vrf.io.reads(i).rsp
    }
    assert(!(arithmetic.io.busy && element.io.busy), "both vector units busy")
    // vcpop.m, vfirst.m and vmv.x.s beside the units, on port 5 or the shared port 3
    val scalarRead = scalarSources generate new VectorScalarRead(vrf.p, XLEN, elen)
    if (scalarSources) {
      scalarRead.io.v0 := vrf.io.v0
      if (!sharedReadPort) vrf.io.reads(5).cmd := scalarRead.io.read.cmd
      scalarRead.io.read.rsp := vrf.io.reads(if (sharedReadPort) 3 else 5).rsp
    }
    val indexRead = Flow(UInt(vrf.p.addressWidth bits))
    if (!withMemory) indexRead.setIdle()
    if (!memoryOverlap) {
      vrf.io.reads(0).cmd := indexRead
      when(arithmetic.io.busy) { vrf.io.reads(0).cmd := arithmetic.io.reads(0).cmd }
      when(element.io.busy) { vrf.io.reads(0).cmd := element.io.reads(0).cmd }
      vrf.io.reads(1).cmd := arithmetic.io.reads(1).cmd
      when(element.io.busy) { vrf.io.reads(1).cmd := element.io.reads(1).cmd }
    }
    // Port C belongs to a unit from its command until done, otherwise to the memory side
    val storeRead = Flow(UInt(vrf.p.addressWidth bits))
    if (!withMemory) storeRead.setIdle()
    // With memoryOverlap, store data and indices have ports 3 and 4 and the units keep ports 0 to 2
    val storePort = if (memoryOverlap) 3 else 2
    val indexPort = if (memoryOverlap) 4 else 0
    if (!memoryOverlap) {
      vrf.io.reads(2).cmd := storeRead
      when(arithmetic.io.busy) { vrf.io.reads(2).cmd := arithmetic.io.reads(2).cmd }
      when(element.io.busy) { vrf.io.reads(2).cmd := element.io.reads(2).cmd }
    } else {
      for (i <- 0 until 3) {
        vrf.io.reads(i).cmd := arithmetic.io.reads(i).cmd
        when(element.io.busy) { vrf.io.reads(i).cmd := element.io.reads(i).cmd }
      }
      if (!sharedReadPort) {
        vrf.io.reads(storePort).cmd := storeRead
        vrf.io.reads(indexPort).cmd := indexRead
      }
    }
    // One port for every reader beside the units. Scalar sources go first, since they hold E0, then the engine,
    // then slow-path indices and store data. The slow path never runs beside the other two.
    val side = sharedReadPort generate new Area {
      val port = vrf.io.reads(3)
      val scalar, engine = Flow(UInt(vrf.p.addressWidth bits))
      if (scalarSources) scalar := scalarRead.io.read.cmd else scalar.setIdle()
      if (!memoryDecoupled) engine.setIdle()
      val engineGrant = engine.valid && !scalar.valid
      val indexGrant = indexRead.valid && !scalar.valid && !engine.valid
      val dataGrant = storeRead.valid && !scalar.valid && !engine.valid && !indexRead.valid
      port.cmd.valid := scalar.valid || engine.valid || indexRead.valid || storeRead.valid
      port.cmd.payload := scalar.valid ? scalar.payload | (engine.valid ? engine.payload | (indexRead.valid ? indexRead.payload | storeRead.payload))
      // Slow-path readers keep their last response over freezes, while the port serves the next read
      def held(grant : Bool) : Bits = {
        val fresh = RegNext(grant) init(False)
        val last = RegNextWhen(port.rsp, fresh)
        fresh ? port.rsp | last
      }
      val indexRsp = held(indexGrant)
      val dataRsp = held(dataGrant)
      assert(!(storeRead.valid && !dataGrant), "vector store data read lost the shared VRF port")
    }
    def storeRsp = if (sharedReadPort) side.dataRsp else vrf.io.reads(storePort).rsp
    def indexRsp = if (sharedReadPort) side.indexRsp else vrf.io.reads(indexPort).rsp
    // A load writes the VRF this cycle
    val loadWrite = memoryOverlap generate Bool()
    if (memoryOverlap && !withMemory) loadWrite := False
    for (port <- vrf.io.reads.drop(vrfReadPorts)) {
      port.cmd.valid := False
      port.cmd.payload.assignDontCare()
    }

    val forwarding = chaining generate new Area {
      val olderWrite = Bool()
      val forward = new VectorReadForwarding(vrf.p)
      forward.io.write := vrf.io.writeEvent
      // Load data never forwards into a unit read: no older unit reads what a running load writes
      if (memoryOverlap && !loadWritePort) forward.io.write.valid.allowOverride() := vrf.io.writeEvent.valid && !loadWrite
      forward.io.older := olderWrite && arithmetic.io.busy && !element.io.busy && !vrf.io.initHold
      for (i <- 0 until 3) {
        forward.io.reads(i).cmd := arithmetic.io.reads(i).cmd
        forward.io.raw(i) := vrf.io.reads(i).rsp
        arithmetic.io.reads(i).rsp := forward.io.reads(i).rsp
      }
    }

    // log2(VLMAX) = log2(VLEN) - log2(SEW) + log2(LMUL), only meaningful for a legal vtype
    def vlmaxOf(vsew : UInt, vlmul : Bits) : UInt = {
      val shift = S(log2Up(vlen) - 3, 5 bits) + vlmul.asSInt.resize(5) - vsew.resize(5).asSInt
      (U(1, vlWidth bits) << shift.asUInt.resize(log2Up(vlWidth))).resize(vlWidth)
    }
    // Element size from the memory width code: 8, 16, 32 or, with ELEN 64, 64 bits
    def sizeOf(uop : Bits) : UInt = if (elen == 64)
      uop(Const.funct3Range).mux(B"000" -> U(0, 2 bits), B"101" -> U(1, 2 bits), B"111" -> U(3, 2 bits), default -> U(2, 2 bits))
    else uop(Const.funct3Range).mux(B"000" -> U(0, 2 bits), B"101" -> U(1, 2 bits), default -> U(2, 2 bits))
    // log2 of the memory EEW in bits
    def eewLog2Of(width : Bits) : SInt = if (elen == 64)
      width.mux(B"101" -> S(4, 5 bits), B"110" -> S(5, 5 bits), B"111" -> S(6, 5 bits), default -> S(3, 5 bits))
    else width.mux(B"101" -> S(4, 5 bits), B"110" -> S(5, 5 bits), default -> S(3, 5 bits))
    def indexed(uop : Bits) : Bool = uop(26)
    def strided(uop : Bits) : Bool = uop(27 downto 26) === B"10"
    def whole(uop : Bits) : Bool = uop(27 downto 26) === 0 && uop(Const.rs2Range) === 8
    def maskMemory(uop : Bits) : Bool = uop(27 downto 26) === 0 && uop(Const.rs2Range) === 11
    def faultOnlyFirst(uop : Bits) : Bool = uop(27 downto 26) === 0 && uop(Const.rs2Range) === 16
    def dataSize(uop : Bits) : UInt = indexed(uop) ? vcs.vtype.vsew.resize(2) | sizeOf(uop)
    // Fields per element minus one; whole-register transfers use nf as the register count
    def fieldsOf(uop : Bits) : UInt = whole(uop) ? U(0, 3 bits) | uop(31 downto 29).asUInt
    // log2 of the data EMUL: LMUL for indexed, EEW / SEW * LMUL otherwise (norm:vector_ls_indexed_op)
    def dataLog2Of(uop : Bits) : SInt = {
      val lmul = vcs.vtype.vlmul.asSInt.resize(5)
      val eewLog2 = eewLog2Of(uop(Const.funct3Range))
      indexed(uop) ? lmul | (eewLog2 - S(3, 5 bits) - vcs.vtype.vsew.resize(5).asSInt + lmul)
    }
    // Field f of a segment lives in register vd + f * max(EMUL, 1)
    def fieldReg(uop : Bits, field : UInt) : UInt = {
      val log2 = dataLog2Of(uop)
      val shift = (log2 <= S(0)) ? U(0, 2 bits) | log2.asUInt.resize(2)
      (uop(Const.rdRange).asUInt.resize(6) + (field.resize(6) << shift).resize(6)).resize(5)
    }
    // Byte offset of an element in its register group, and the VRF word holding it; a group has at most 8 registers
    def groupOffset(index : UInt, size : UInt) : UInt = (index.resize(log2Up(vlen)) << size).resize(log2Up(vlen))
    def wordOf(vreg : UInt, offset : UInt) : UInt =
      ((vreg.resize(vrf.p.addressWidth) << vrf.p.beatWidth) + (offset >> log2Up(vrf.p.beatBytes)).resized).resize(vrf.p.addressWidth)
    val split = withMemory && lsu.vectorSplit
    val beats = withMemory && lsu.vectorBeat
    val DESCRIPTOR = Payload(VectorMemoryDescriptor(vcs.vstartWidth, split, beats, dlen / 8, memoryCheck, segmentBeats))
    val lsuBytes = (if (withMemory) lsu.vectorWordWidth else LSLEN.get) / 8 // a beat moves one L1 word
    require(!segmentBeats || beats && lsuBytes == dlen / 8 && lsuBytes >= 8, "segmentBeats needs beats of L1 words as wide as DLEN, at least 8 bytes")
    // Unit-stride forms without segments; whole-register and mask transfers count their nf as registers
    def unitStride(uop : Bits) : Bool = uop(27 downto 26) === 0 && (whole(uop) || maskMemory(uop) ||
      (uop(Const.rs2Range) === 0 || faultOnlyFirst(uop)) && uop(31 downto 29) === 0)

    // log2 EMUL of an operand class; classes without a group check as one register
    def emulOf(cls : UInt, lmul : SInt, nreg : SInt) : SInt = cls.mux(Seq[(Any, SInt)](
      U(VectorEmul.L) -> lmul.resize(4),
      U(VectorEmul.L2) -> (lmul.resize(4) - 1),
      U(VectorEmul.L4) -> (lmul.resize(4) - 2),
      U(VectorEmul.N) -> nreg,
      U(VectorEmul.W) -> (lmul.resize(4) + 1),
      U(VectorEmul.INDEX16) -> (lmul.resize(4) + 1 - vcs.vtype.vsew.resize(4).asSInt)) ++
      (if (elen == 64) Seq(U(VectorEmul.L8) -> (lmul.resize(4) - 3)) else Nil) ++
      Seq(default -> S(0, 4 bits)) : _*
    )
    // A register group of 2^log2 registers starts at a multiple of 2^log2
    def aligned(reg : UInt, log2 : SInt) : Bool = {
      val mask = ((U(1, 4 bits) << log2.asUInt.resize(2)) - 1).resize(3)
      log2 <= S(0) || (reg(2 downto 0) & mask) === 0
    }
    // Registers occupied by a group: 2^log2, at least one
    def groupSize(log2 : SInt) : UInt = (log2 <= S(0)) ? U(1, 4 bits) | (U(1, 4 bits) << log2.asUInt.resize(2))
    // Overlap of two aligned groups; a misaligned group is illegal anyway
    def overlapped(a : UInt, aLog2 : SInt, b : UInt, bLog2 : SInt) : Bool = {
      val span = ((aLog2 > bLog2) ? groupSize(aLog2) | groupSize(bLog2)).resize(5)
      (a & ~(span - 1)) === (b & ~(span - 1))
    }

    val e0 = new layer.Execute(0) {
      val vtype = vcs.vtype
      val vd = Decode.UOP(Const.rdRange).asUInt
      val vs1 = Decode.UOP(Const.rs1Range).asUInt
      val vs2 = Decode.UOP(Const.rs2Range).asUInt
      val vm = Decode.UOP(25)

      val legality = new Area {
        val lmul = vtype.vlmul.asSInt
        // imm[2:0] = NREG - 1 is 0, 1, 3 or 7 (norm:vmv-nr-r_enc)
        val imm = Decode.UOP(17 downto 15)
        val nreg = imm(2) ? S(3, 4 bits) | (imm(1) ? S(2, 4 bits) | (imm(0) ? S(1, 4 bits) | S(0, 4 bits)))
        val width = Decode.UOP(Const.funct3Range)
        val eewLog2 = eewLog2Of(width)
        val emul = eewLog2 - S(3, 5 bits) - vtype.vsew.resize(5).asSInt + lmul.resize(5)
        val emulOk = emul >= S(-3) && emul <= S(3)

        val vill = CHECK_VILL && vtype.vill
        val vstart = CHECK_VSTART && vcs.vstart =/= 0
        val group = !aligned(vd, emulOf(EMUL_VD, lmul, nreg)) || !aligned(vs1, emulOf(EMUL_VS1, lmul, nreg)) || !aligned(vs2, emulOf(EMUL_VS2, lmul, nreg))
        val maskOverlap = MASK_NOT_V0 && !vm && vd === 0
        val wholeLog2 = Decode.UOP(31) ? S(3, 4 bits) | (Decode.UOP(30) ? S(2, 4 bits) | (Decode.UOP(29) ? S(1, 4 bits) | S(0, 4 bits)))
        val dataLog2 = dataLog2Of(Decode.UOP).resize(4)
        val indexLog2 = emul.resize(4)
        // Segments: nf groups of max(EMUL, 1) registers, at most 8 and within v31 (norm:vector_ls_seg_op)
        val segment = Decode.UOP(31 downto 29) =/= 0
        val span = ((Decode.UOP(31 downto 29).asUInt.resize(4) + 1) * groupSize(dataLog2)).resize(7)
        val segmentRange = span > 8 || vd.resize(7) + span > 32
        val segmentOverlap = vd.resize(7) < vs2.resize(7) + groupSize(indexLog2) && vs2.resize(7) < vd.resize(7) + span
        val memoryOverlap = overlapped(vd, dataLog2, vs2, indexLog2)
        val indexHighest = indexLog2 >= 0 && vs2.resize(6) + groupSize(indexLog2) === vd.resize(6) + groupSize(dataLog2)
        val badIndexOverlap = memoryOverlap && (
          (sizeOf(Decode.UOP) > vtype.vsew && vd =/= vs2) ||
          (sizeOf(Decode.UOP) < vtype.vsew && !indexHighest))
        val mem = MEM && (whole(Decode.UOP) ? !aligned(vd, wholeLog2) |
          (!maskMemory(Decode.UOP) && (!emulOk || !aligned(vd, dataLog2) ||
            segmentRange || (indexed(Decode.UOP) && (!aligned(vs2, indexLog2) ||
              (!Decode.UOP(5) && (segment ? segmentOverlap | badIndexOverlap)))))))
        // A smaller source may overlap vd only in its highest part, and only with EMUL >= 1 (norm:vreg_overlap_legal)
        val vdLog2 = emulOf(EMUL_VD, lmul, nreg)
        val vs2Log2 = emulOf(EMUL_VS2, lmul, nreg)
        def highest(vs : UInt, log2 : SInt) = log2 >= S(0) && vs.resize(6) + groupSize(log2) === vd.resize(6) + groupSize(vdLog2)
        val vs1Log2 = emulOf(EMUL_VS1, lmul, nreg)
        val widen = OVERLAP_VS2 === VectorOverlap.WIDEN && overlapped(vd, vdLog2, vs2, vs2Log2) && !highest(vs2, vs2Log2) ||
          OVERLAP_VS1 === VectorOverlap.WIDEN && overlapped(vd, vdLog2, vs1, vs1Log2) && !highest(vs1, vs1Log2)
        // A smaller vd may overlap a source group only at its base (norm:vreg_overlap_legal)
        val baseVs2 = OVERLAP_VS2 === VectorOverlap.BASE && overlapped(vd, vdLog2, vs2, vs2Log2) && vd =/= vs2
        val baseVs1 = OVERLAP_VS1 === VectorOverlap.BASE && overlapped(vd, vdLog2, vs1, vs1Log2) && vd =/= vs1
        val disjoint = OVERLAP_VS2 === VectorOverlap.DISJOINT && overlapped(vd, vdLog2, vs2, vs2Log2) ||
          OVERLAP_VS1 === VectorOverlap.DISJOINT && overlapped(vd, vdLog2, vs1, vs1Log2)
        val indexRange = EMUL_VS1 === VectorEmul.INDEX16 && (vs1Log2 < -3 || vs1Log2 > 3)
        val wideSew = log2Up(elen / 8)
        val range = if (elen == 64) RANGE.mux(
          U(VectorRange.EXT2) -> (vtype.vsew === 0),
          U(VectorRange.EXT4) -> (vtype.vsew < 2),
          U(VectorRange.WIDE) -> (vtype.vsew === wideSew || vtype.vlmul === B"011"),
          U(VectorRange.WIDE_SCALAR) -> (vtype.vsew === wideSew),
          U(VectorRange.NO64) -> (vtype.vsew === 3),
          U(VectorRange.EXT8) -> (vtype.vsew < 3),
          default -> False
        ) else RANGE.mux(
          U(VectorRange.EXT2) -> (vtype.vsew === 0),
          U(VectorRange.EXT4) -> (vtype.vsew < 2),
          U(VectorRange.WIDE) -> (vtype.vsew === wideSew || vtype.vlmul === B"011"),
          U(VectorRange.WIDE_SCALAR) -> (vtype.vsew === wideSew),
          default -> False
        )
        val illegal = vill || vstart || group || maskOverlap || mem || widen || baseVs2 || baseVs1 || disjoint || indexRange || range
      }

      val sel = isValid && SEL
      val fire = sel && isReady && !legality.illegal
      val ILLEGAL = insert(legality.illegal)
      when(sel && legality.illegal) {
        bypass(Global.TRAP) := True
        bypass(Global.COMMIT) := False
      }

      // Data instructions are irrevocable here; preliminary range checks can still be squashed.
      when(sel && !legality.illegal && (if (memoryCheck) !MEM || !apply(DESCRIPTOR).check.enable else True)) {
        vcs.setDirty := True
      }

      val vset = new Area {
        val rs1 = up(elp(IntRegFile, RS1)).asUInt
        val rs2 = up(elp(IntRegFile, RS2))
        val bits = Bits(XLEN bits)
        bits := VSET_REG ? rs2 | (VSET_IMM ? Decode.UOP(29 downto 20).resize(XLEN) | Decode.UOP(30 downto 20).resize(XLEN))
        val vsew = bits(5 downto 3).asUInt
        val vlmul = bits(2 downto 0)
        // SEW <= LMUL * ELEN; LMUL 100 is reserved (norm:vtype_lmul_fval_rsv)
        val lmulOk = vlmul.mux(
          B"100" -> False,
          B"101" -> (if (elen == 64) vsew === 0 else False),
          B"110" -> (if (elen == 64) vsew <= 1 else vsew === 0),
          B"111" -> (if (elen == 64) vsew <= 2 else vsew <= 1),
          default -> True
        )
        val typeOk = bits(XLEN - 1 downto 8) === 0 && vsew <= log2Up(elen / 8) && lmulOk
        val vlmax = vlmaxOf(vsew, vlmul)
        val oldVlmax = vtype.vill ? U(0, vlWidth bits) | vlmaxOf(vtype.vsew, vtype.vlmul)

        val rs1Zero = Decode.UOP(Const.rs1Range) === 0
        val rdZero = Decode.UOP(Const.rdRange) === 0
        val keepVl = !VSET_IMM && rs1Zero && rdZero // x0, x0: keep vl, reserved if VLMAX changes
        val toVlmax = !VSET_IMM && rs1Zero
        val vill = !typeOk || keepVl && vlmax =/= oldVlmax
        val avl = VSET_IMM ? Decode.UOP(Const.rs1Range).asUInt.resize(XLEN) | rs1
        val vl = vill ? U(0, vlWidth bits) | (keepVl ? vcs.vl | ((toVlmax || avl >= vlmax.resize(XLEN)) ? vlmax | avl.resize(vlWidth)))

        when(fire && VSET) {
          vcs.configWrite.valid := True
          vcs.configWrite.vl := vl
          vcs.configWrite.vtype.vill := vill
          vcs.configWrite.vtype.vma := !vill && bits(7)
          vcs.configWrite.vtype.vta := !vill && bits(6)
          vcs.configWrite.vtype.vsew := vill ? U(0, 3 bits) | vsew
          vcs.configWrite.vtype.vlmul := vill ? B(0, 3 bits) | vlmul
          vcs.vstartWrite.valid := True
          vcs.vstartWrite.payload := 0
        }
        RESULT := ELEMENT ? element.io.result | ((SHAPE === VectorShape.SCALAR_READ) ? arithmetic.io.result | vl.resize(XLEN).asBits)
      }

      val decoupled = queueDepth > 0
      val queue = decoupled generate new Area {
        val q = new VectorQueue(vrf.p, XLEN, queueDepth, beatSlides, beatCompress, overlapIssue, beatMul, chaining, classOverlap, memoryOverlap,
          if (memoryDecoupled) 4 else 0, compact = asicOpt)
        val pp = host[PrivilegedPlugin]
        val forceSync = if (pp.p.withDebug) pp.logic.harts(0).debugMode || pp.logic.harts(0).debug.dcsr.step else False
        // Everything without a scalar result; in debug mode or while stepping, everything runs synchronously
        val queued = (ARITH && SHAPE =/= VectorShape.SCALAR_READ ||
          ELEMENT && ELEMENT_OP =/= VectorElementOp.CPOP && ELEMENT_OP =/= VectorElementOp.FIRST) && !forceSync
        val accept = fire && queued
        val e0Arith = Flow(VectorArithmeticCmd(vrf.p, XLEN, beatSlides, beatCompress, beatMul))
        val e0Element = Flow(VectorElementCmd(vrf.p, XLEN))
        q.push.valid := accept
        q.push.element := ELEMENT
        q.push.arith := e0Arith.payload
        if (asicOpt) q.push.arith.scalar.allowOverride() := ELEMENT ? e0Element.payload.scalar | e0Arith.payload.scalar
        else q.push.elem := e0Element.payload
        q.done := arithmetic.io.done || element.io.done
        if (overlapIssue) {
          // Whole registers read and written, from the shape and the operand groups of the legality checks
          def regs(reg : UInt, log2 : SInt) : Bits = ((((U(1, 9 bits) << groupSize(log2)) - 1).resize(32)) << reg).resize(32).asBits
          val l = legality
          val op = ALU_OP
          val scanOp = op === VectorAluOp.MSBF || op === VectorAluOp.MSIF || op === VectorAluOp.MSOF
          val readsVs2 = SHAPE === VectorShape.SCALAR_READ || SHAPE =/= VectorShape.SCALAR_WRITE && op =/= VectorAluOp.MOVE && op =/= VectorAluOp.INDEX
          val noVs1 = List(VectorShape.SCALAR_READ, VectorShape.EXT2, VectorShape.EXT4, VectorShape.EXT8, VectorShape.WHOLE).map(SHAPE === _).orR
          val readsVs1 = !SCALAR_OPERAND && !noVs1 && op =/= VectorAluOp.INDEX && !scanOp
          val mulAccumulator = if (beatMul) BEAT_MUL && (ELEMENT_OP === VectorElementOp.MACC ||
            ELEMENT_OP === VectorElementOp.MADD || ELEMENT_OP === VectorElementOp.WMACC) else False
          val readsVd = if (beatMul) SHAPE === VectorShape.MASK_DST || SHAPE === VectorShape.MASK_MM || mulAccumulator
            else SHAPE === VectorShape.MASK_DST || SHAPE === VectorShape.MASK_MM
          val readsV0 = !vm || MASK_DATA
          q.push.reads := (readsVs2 ? regs(vs2, l.vs2Log2) | B(0, 32 bits)) | (readsVs1 ? regs(vs1, l.vs1Log2) | B(0, 32 bits)) |
            (readsVd ? regs(vd, if (beatMul) mulAccumulator ? l.vdLog2 | S(0, 4 bits) else S(0, 4 bits)) | B(0, 32 bits)) | (readsV0 ? B(1, 32 bits) | B(0, 32 bits))
          if (asicOpt) q.push.span := (l.vdLog2 <= S(0)) ? U(0, 2 bits) | l.vdLog2.asUInt.resize(2)
          else q.push.writes := regs(vd, l.vdLog2)
          if (chaining) {
            forwarding.olderWrite := q.running && q.words.older(arithmetic.io.writeTag, arithmetic.io.readTag)
            q.push.shadow := readsV0
            q.words.progress := arithmetic.io.progress
            q.words.progress.valid.allowOverride() := arithmetic.io.progress.valid && q.running
            q.words.consumer := arithmetic.io.readTag
            q.words.reads := arithmetic.io.candidates
            arithmetic.io.sourceReady := q.words.ready
          }
          q.beatReady := arithmetic.io.ready
          if (memoryOverlap) {
            // Only queued commands own tags; a synchronous command issues under a stale one
            q.memory.drained.valid := arithmetic.io.drained.valid && q.running
            q.memory.drained.payload := arithmetic.io.drained.payload
          }
          if (classOverlap) q.beatTailMultiply := arithmetic.io.tailMultiply
          arithmetic.io.tag := q.head.tag
        }
        // A unit takes the queue head on a pop, or a synchronizing command from E0 once nothing is outstanding
        // With scalarSources a scalar result starts once nothing outstanding writes vs2 or its mask
        val sources = scalarSources generate new Area {
          val memoryQuiet = Bool()
          val take = (ARITH && SHAPE === VectorShape.SCALAR_READ ||
            ELEMENT && (ELEMENT_OP === VectorElementOp.CPOP || ELEMENT_OP === VectorElementOp.FIRST)) && !forceSync
          val regs = UIntToOh(vs2, 32) | ((ELEMENT && !vm) ? B(1, 32 bits) | B(0, 32 bits))
          val engineClear = if (memoryDecoupled) !(0 until q.engineSlots).map(k => q.engine.live(k) && (q.engine.writes(k) & regs).orR).orR else True
          val clear = !(regs & q.memory.pendingWrites).orR && engineClear && memoryQuiet
        }
        val syncGo = q.idle && !queued && (if (scalarSources) !sources.take else True)
        arithmetic.io.cmd.valid := q.pop && !q.head.element || e0Arith.valid && syncGo
        arithmetic.io.cmd.payload := q.pop ? q.head.arith | e0Arith.payload
        element.io.cmd.valid := q.pop && q.head.element || e0Element.valid && syncGo
        element.io.cmd.payload := q.pop ? q.head.elemCmd | e0Element.payload
      }

      val sequencer = new Area {
        val started, completed = RegInit(False)
        def armCmd = if (decoupled) queue.e0Arith else arithmetic.io.cmd
        def elemCmd = if (decoupled) queue.e0Element else element.io.cmd
        armCmd.valid := sel && ARITH && !legality.illegal && !started
        armCmd.vd := vd
        armCmd.vs1 := vs1
        armCmd.vs2 := vs2
        armCmd.vl := vcs.vl
        armCmd.vstart := vcs.vstart
        armCmd.sew := vtype.vsew.resized
        armCmd.shape := SHAPE
        armCmd.op := ALU_OP
        armCmd.scalar := IMMEDIATE ? (if (elen == 64 || beatSlides) UNSIGNED_IMMEDIATE ? Decode.UOP(Const.rs1Range).resize(XLEN) |
          Decode.UOP(Const.rs1Range).asSInt.resize(XLEN).asBits else Decode.UOP(Const.rs1Range).asSInt.resize(XLEN).asBits) | up(elp(IntRegFile, RS1))
        armCmd.scalarOperand := SCALAR_OPERAND
        armCmd.unmasked := vm
        armCmd.maskData := MASK_DATA
        armCmd.signed := SIGNED
        armCmd.saturate := SATURATE
        armCmd.vxrm := vcs.vxrm
        armCmd.nreg := Decode.UOP(17 downto 15).asUInt.resize(4) + 1
        if (beatMul) {
          armCmd.multiply := BEAT_MUL
          armCmd.mulOp := ELEMENT_OP
          armCmd.signedVs1 := SIGNED_VS1
          armCmd.negate := NEGATE
        }
        if (beatSlides) {
          armCmd.vlmax := vlmaxOf(vtype.vsew, vtype.vlmul)
          // funct6 bit 0 selects down; the OPMVX forms are vslide1up and vslide1down
          armCmd.slide := (Decode.UOP(Const.funct3Range) === B"110") ## Decode.UOP(26)
        }
        if (beatCompress) armCmd.compress := BEAT_COMPRESS
        elemCmd.valid := sel && ELEMENT && !legality.illegal && !started
        elemCmd.vd := vd
        elemCmd.vs1 := vs1
        elemCmd.vs2 := vs2
        elemCmd.vl := vcs.vl
        elemCmd.vlmax := vlmaxOf(vtype.vsew, vtype.vlmul)
        elemCmd.sew := vtype.vsew.resized
        elemCmd.op := ELEMENT_OP
        elemCmd.scalar := IMMEDIATE ? Decode.UOP(19 downto 15).resize(XLEN) | up(elp(IntRegFile, RS1))
        elemCmd.scalarOperand := SCALAR_OPERAND
        elemCmd.unmasked := vm
        elemCmd.signed := SIGNED
        elemCmd.signedVs1 := SIGNED_VS1
        elemCmd.negate := NEGATE
        elemCmd.vxrm := vcs.vxrm
        val unit = ARITH || ELEMENT
        val illegalHeld = RegInit(False)
        def syncComplete = if (scalarUnfenced) completed || started && unitDone &&
          (ARITH && SHAPE === VectorShape.SCALAR_READ || ELEMENT && (ELEMENT_OP === VectorElementOp.CPOP || ELEMENT_OP === VectorElementOp.FIRST)) else completed
        def hold = if (trapAtE0) sel && unit && !legality.illegal && (if (decoupled) queue.queued ? queue.q.full | !syncComplete else !syncComplete)
          else if (decoupled) sel && unit && (queue.queued ? queue.q.full | !illegalHeld && !syncComplete) else sel && unit && !illegalHeld && !syncComplete
        elp.freezeWhen(hold)
        when(sel && legality.illegal) { illegalHeld := True }
        when(isReady) { illegalHeld := False }
        assert(!(sel && illegalHeld && !legality.illegal), "vector legality changed while the uop was held in E0")
        val readerStart = scalarSources generate (sel && queue.sources.take && !legality.illegal && !started && queue.sources.clear)
        def unitStarts = if (scalarSources) (armCmd.valid || elemCmd.valid) && queue.syncGo || readerStart
          else if (decoupled) (armCmd.valid || elemCmd.valid) && queue.syncGo else arithmetic.io.cmd.valid || element.io.cmd.valid
        def unitDone = if (scalarSources) queue.sources.take ? scalarRead.io.done | (arithmetic.io.done || element.io.done) && !queue.q.running
          else if (decoupled) (arithmetic.io.done || element.io.done) && !queue.q.running else arithmetic.io.done || element.io.done
        if (scalarSources) {
          scalarRead.io.cmd.valid := readerStart
          scalarRead.io.cmd.op := ARITH ? U(VectorScalarReadOp.MOVE, 2 bits) | ((ELEMENT_OP === VectorElementOp.CPOP) ?
            U(VectorScalarReadOp.CPOP, 2 bits) | U(VectorScalarReadOp.FIRST, 2 bits))
          scalarRead.io.cmd.vs2 := vs2
          scalarRead.io.cmd.vl := vcs.vl.resized
          scalarRead.io.cmd.sew := vtype.vsew.resized
          scalarRead.io.cmd.unmasked := vm
          when(queue.sources.take) { RESULT := scalarRead.io.result }
        }
        when(unitStarts) { started := True }
        when(unitDone) { completed := True }
        when(fire && unit) {
          started := False
          completed := False
          vcs.vstartWrite.valid := True
          vcs.vstartWrite.payload := 0
          when(ARITH ? arithmetic.io.saturated | element.io.saturated) { vcs.vxsatSet := True }
        }
        // An accepted uop never writes vstart (it is 0 already); its vxsat is set when it completes
        if (decoupled) {
          when(queue.accept) {
            vcs.vstartWrite.valid := False
            vcs.vxsatSet := False
          }
          when(queue.q.complete && (queue.q.runningElement ? element.io.saturated | arithmetic.io.saturated)) { vcs.vxsatSet := True }
        }
      }
    }

    val e1 = new layer.Execute(1) {
      wb.valid := SEL && !MEM
      wb.payload := RESULT
    }

    val illegalTrap = new layer.Execute(trapStage) {
      val trap = isValid && SEL && e0.ILLEGAL
      flushPort.valid := trap
      flushPort.hartId := Global.HART_ID
      flushPort.uopId := Decode.UOP_ID
      flushPort.laneAge := Execute.LANE_AGE
      flushPort.self := False

      trapPort.valid := trap
      trapPort.exception := True
      trapPort.code := CSR.MCAUSE_ENUM.ILLEGAL_INSTRUCTION
      trapPort.tval := Decode.UOP.resized
      trapPort.tval2 := 0
      trapPort.arg := 0
      trapPort.laneAge := Execute.LANE_AGE
      trapPort.hartId := Global.HART_ID
    }


    if (!trapAtE0) illegalTrap.trap.setCompositeName(e1, "trap")

    // Committed unit-stride transfers, moved after their range check
    val engine = memoryDecoupled generate new VectorMemoryEngine(vrf.p, vlen, XLEN.get, Global.PC_WIDTH.get, Global.PHYSICAL_WIDTH.get,
      lsu.vectorWordWidth / 8, e0.queue.q.tagCount, lsu.vectorStoreBufferPtrWidth, enginePort, scalarCompare = scalarCompare,
      oneReadPort = sharedReadPort)

    // One LSU micro-op per field of each active element; the descriptor travels with it from the dispatch insert node.
    val memory = withMemory generate new Area {
      val port = lsuPort
      val seq = dp.logic.sequencer.port
      val walker = new VectorElementWalker(vlen, split, beats, dlen / 8)
      val resume = RegInit(False) // an element retries after REDO or a TLB refill
      val resumeField = Reg(UInt(3 bits)) init(0) // the field it retries from
      // Fault-only-first: the trap controller may turn the exception of an element past 0 into a trim,
      // after which the refetched instruction only writes vl := trimIndex
      val armed, trim = RegInit(False)
      val triggerPending = RegInit(False)
      val triggerAddress = Reg(UInt(XLEN bits))
      val trimIndex = Reg(UInt(vcs.vstartWidth bits)) init(0)
      val inflight = host.list[InflightService].map(_.hasInflight(0)).orR
      val count = UInt(vlWidth bits)
      val nreg = seq.uop(31 downto 29).asUInt.resize(vlWidth) + 1
      count := vcs.vl
      when(maskMemory(seq.uop)) { count := ((vcs.vl.resize(vlWidth + 1) + 7) >> 3).resized }
      when(whole(seq.uop)) { count := ((nreg << (log2Up(vlen) - 3)) >> sizeOf(seq.uop)).resized }
      when(trim) { count := 0 }
      val check = memoryCheck generate new Area {
        val pp = host[PrivilegedPlugin]
        val slow = RegInit(False)
        val issued, passed, dataIssued = RegInit(False)
        val forceSync = if (pp.p.withDebug) pp.logic.harts(0).debugMode || pp.logic.harts(0).debug.dcsr.step else False
        val triggers = if (pp.p.debugTriggersLsu && pp.p.debugTriggers > 0) pp.logic.harts(0).trigger.slots.map(s =>
          (s.tdata1.m || s.tdata1.s || s.tdata1.u) && (s.tdata1.load || s.tdata1.store)).orR else False
        val eligible = unitStride(seq.uop) && vcs.vstart < count && !slow && !forceSync && !triggers && Bool(host[vexiiriscv.memory.PmpService].getPmpNum() == 0)
        val sending = seq.valid && seq.first && eligible
        val dataFirst = seq.first || issued && !dataIssued
        val statePending = (-1 to lsu.timingParameter.ctrlAt).map(i => elp.execute(i).isValid && elp.execute(i)(MEM)).orR
        val sampledVl = Reg(cloneOf(vcs.vl))
        val sampledType = Reg(cloneOf(vcs.vtype))
        val sampledStart = Reg(cloneOf(vcs.vstart))
        when(e0.fire && e0(MEM) && e0(DESCRIPTOR).check.enable) {
          sampledVl := vcs.vl; sampledType := vcs.vtype; sampledStart := vcs.vstart
        }
        when(seq.fire && sending) { issued := True }
        when(seq.fire && !sending) { dataIssued := True }
        when(!seq.valid || seq.cancel || seq.fire && seq.last && !sending) { issued := False; passed := False; dataIssued := False }
      }
      val dataFirst = if (memoryCheck) check.dataFirst else seq.first
      walker.io.advance := seq.fire && (if (memoryCheck) !check.sending else True)
      // Older instructions have left, so vl, vstart and v0 are final; the first micro-op uses that sample
      // The walker takes evl and vm sampled a cycle earlier, so it starts only once both held for that cycle
      val evl = RegNext(count)
      val unmasked = RegNext(seq.uop(25))
      walker.io.start := seq.valid && dataFirst && (if (memoryCheck) !check.sending && (!check.issued || check.passed) else True) && !inflight && !seq.fire && evl === count && unmasked === seq.uop(25)

      // Whole registers the candidate reads and writes, all fields and the full group whatever vl and the mask;
      // forms whose registers are not a legal group get no footprint and wait for an idle queue
      val footprint = memoryOverlap generate new Area {
        val uop = seq.uop
        val vtype = vcs.vtype
        val load = !uop(5)
        val vd = uop(Const.rdRange).asUInt
        val vs2 = uop(Const.rs2Range).asUInt
        val nf = uop(31 downto 29).asUInt
        val wholeReg = whole(uop)
        val maskReg = maskMemory(uop)
        val dataLog2 = dataLog2Of(uop)
        val indexLog2 = eewLog2Of(uop(Const.funct3Range)) - S(3, 5 bits) - vtype.vsew.resize(5).asSInt + vtype.vlmul.asSInt.resize(5)
        val inRange = dataLog2 >= S(-3) && dataLog2 <= S(3) && (!indexed(uop) || indexLog2 >= S(-3) && indexLog2 <= S(3))
        val data4 = dataLog2.resize(4)
        val index4 = indexLog2.resize(4)
        val wholeLog2 = nf.mux(0 -> S(0, 4 bits), 1 -> S(1, 4 bits), 3 -> S(2, 4 bits), default -> S(3, 4 bits))
        val wholeOk = nf === 0 || nf === 1 || nf === 3 || nf === 7
        // Fields of a segment are consecutive groups of max(EMUL, 1) registers
        val span = UInt(7 bits)
        span := ((nf.resize(4) + 1) * groupSize(data4)).resize(7)
        when(wholeReg) { span := (nf.resize(7) + 1) }
        when(maskReg) { span := 1 }
        val shapeOk = wholeReg ? (wholeOk && aligned(vd, wholeLog2)) | (maskReg || inRange && aligned(vd, data4) &&
          span <= 8 && (!indexed(uop) || aligned(vs2, index4)))
        val ok = shapeOk && vd.resize(7) + span <= 32 && (wholeReg || !vtype.vill)
        def run(base : UInt, n : UInt) : Bits = (((U(1, 33 bits) << n) - 1).resize(32) << base).resize(32).asBits
        val data = run(vd, span)
        val index = (indexed(uop) && !wholeReg && !maskReg) ? run(vs2, groupSize(index4).resize(7)) | B(0, 32 bits)
        val v0 = (!uop(25)) ? B(1, 32 bits) | B(0, 32 bits)
        val reads = load ? (index | v0) | (data | index | v0)
        val writes = load ? data | B(0, 32 bits)
      }
      // Registered permission for a footprint: computed while nothing older can still be accepted. Pops and
      // completions only remove hazards, so it holds a cycle later for the same registers.
      val permission = memoryOverlap generate new Area {
        val q = e0.queue.q
        val sample = seq.valid && dataFirst && !inflight && !seq.cancel && footprint.ok && !q.push.valid
        val valid = RegNext(sample && q.memory.clear(footprint.reads, footprint.writes)) init(False)
        val reads = RegNext(footprint.reads)
        val writes = RegNext(footprint.writes)
        val current = valid && footprint.ok && reads === footprint.reads && writes === footprint.writes
      }
      // Memory starts once no accepted arithmetic is outstanding, or with memoryOverlap once none conflicts
      if (e0.decoupled) when(if (memoryOverlap) !e0.queue.q.idle && !permission.current else !e0.queue.q.idle) { walker.io.start := False }
      walker.io.evl := evl
      walker.io.vstart := vcs.vstart
      walker.io.unmasked := unmasked
      walker.io.v0 := vrf.io.v0
      if (memoryCheck) when(walker.io.start && check.passed) {
        assert(check.sampledVl === vcs.vl && check.sampledType.asBits === vcs.vtype.asBits && check.sampledStart === vcs.vstart,
          "vector state changed between a clean check and its transfer")
      }
      walker.io.fields := fieldsOf(seq.uop)
      walker.io.startField := resumeField
      // The stride is read from the register file while the walker starts, so the offset multiply does not wait on the
      // lane bypass. No older instruction is in flight then, so every register write has landed.
      for (wb <- host.list[WriteBackPlugin] if wb.rf == IntRegFile) wb.lane match {
        case lane: ExecuteLanePlugin => assert(lane.executeAt + wb.writeAt <= lane.trapAt, "register writes must land while in flight")
        case _ =>
      }
      val stride = Reg(Bits(XLEN bits))
      strideRead.valid := (if (asicOpt) walker.io.start else True) // only the read of the start cycle is kept
      strideRead.address := seq.uop(Const.rs2Range).asUInt.resized
      val sampled = RegNext(walker.io.start) init(False)
      when(sampled) { stride := strideRead.data }
      if (split) walker.io.wide := dataSize(seq.uop) === 3
      // A candidate leaves only by fire or cancel, so an uncancelled sample belongs to the current candidate
      val prepared = RegNext(walker.io.start && !seq.cancel) init(False)
      seq.ready := !dataFirst || prepared && port.storeBufferEmpty
      seq.last := walker.io.last

      // Beats: unit-stride forms with EEW below the LSU width read the base (rs1) on the stride port. Its low bits,
      // one cycle after the sample, set the chunk boundaries, so the first micro-op waits one more cycle.
      val beat = beats generate new Area {
        val elementwise = RegInit(False) // a beat failed: the rest of the instruction goes element-wise
        val refill = RegInit(False) // a beat waits for the page walker; a walk fault also sends it element-wise
        val armed = {
          val pp = host[PrivilegedPlugin]
          if (pp.p.debugTriggersLsu && pp.p.debugTriggers > 0) pp.logic.harts(0).trigger.slots.map(s =>
            (s.tdata1.m || s.tdata1.s || s.tdata1.u) && (s.tdata1.load || s.tdata1.store)).orR else False
        }
        val size = sizeOf(seq.uop)
        val eligible = (if (lsuBytes > 8) unitStride(seq.uop) else unitStride(seq.uop) && size < log2Up(lsuBytes)) && !elementwise && !armed
        when(unitStride(seq.uop)) { strideRead.address := seq.uop(Const.rs1Range).asUInt.resized }
        val candidate = RegNextWhen(eligible, walker.io.start) init(False)
        val ready = RegNext(prepared && walker.io.start && !seq.cancel) init(False)
        when(candidate && !ready) { seq.ready := !dataFirst }

        val chunk = RegInit(False)
        val wordBytes = dlen / 8
        // A VRF word holds whole L1 words; chunk numbers count the L1-word boundaries inside it, at most three
        require(wordBytes % lsuBytes == 0 && wordBytes / lsuBytes <= 3, s"beats need DLEN a multiple of the L1 word, got $dlen / ${lsuBytes * 8}")
        val posWidth = log2Up(wordBytes)
        val wordMask = Reg(UInt(posWidth bits)) init(0)
        val table = Reg(Vec.fill(wordBytes)(UInt(2 bits)))
        val offset = strideRead.data(log2Up(lsuBytes) - 1 downto 0).asUInt
        val aligned = (offset & ((U(1, 3 bits) << size) - 1).resized) === 0
        when(walker.io.start) { chunk := False }
        when(sampled) {
          chunk := candidate && aligned
          wordMask := U(wordBytes - 1, posWidth bits) >> size
          // Chunk number of each element position: the LSU-word boundaries after the word's first element
          for (pos <- 0 until wordBytes) {
            val k = U(pos, posWidth bits) & (U(wordBytes - 1, posWidth bits) >> size)
            val ends = (1 until wordBytes).map(m => U(m, posWidth bits) <= k && (offset + (U(m, 5 bits) << size)).resize(log2Up(lsuBytes)) === 0)
            table(pos) := CountOne(ends).resize(2)
          }
        }
        walker.io.chunk := chunk
        walker.io.wordMask := wordMask
        walker.io.table := table
      }

      // Unmasked unit-stride segment loads from vstart 0: one micro-op per aligned L1 word of the footprint
      // [rs1, rs1 + vl * nf * EEW), at most VLEN / 8 * 8 bytes and so VLEN / W + 1 words of W bytes, into a buffer;
      // then a micro-op without access closes the instruction once every field word is written. A failing word
      // sends the instruction element-wise. An L1 word is one VRF word of W = DLEN / 8 bytes.
      val segment = segmentBeats generate new Area {
        val wBytes = lsuBytes
        val wLog2 = log2Up(wBytes)
        val slots = vlen / wBytes + 1
        val tw = log2Up(vlen) + 2 // footprint bytes plus offset and a field group
        val sw = log2Up(slots * wBytes) // buffer byte select
        require(slots < 32, s"segmentBeats buffers at most 31 words, VLEN $vlen needs $slots")
        val uop = seq.uop
        val nf = uop(31 downto 29).asUInt
        val eligible = uop(27 downto 26) === 0 && uop(Const.rs2Range) === 0 && nf =/= 0 && !uop(5) && uop(25) &&
          vcs.vstart === 0 && vcs.vl =/= 0 && !beat.elementwise && !beat.armed && footprint.ok // legal groups span at most `slots` words
        when(eligible) { strideRead.address := uop(Const.rs1Range).asUInt.resized }
        val candidate = RegNextWhen(eligible, walker.io.start) init(False)
        when(candidate && !beat.ready) { seq.ready := !dataFirst }
        val on = RegInit(False)
        val fields = Reg(UInt(4 bits)) // nf + 1
        val size = Reg(UInt(2 bits))
        val offset = Reg(UInt(wLog2 bits))
        val total = Reg(UInt(tw bits)) // footprint bytes
        val words = Reg(UInt(5 bits))
        val groups = Reg(UInt(5 bits)) // VRF words per field
        val vl = Reg(UInt(vlWidth bits))
        val vd = Reg(UInt(5 bits))
        val stride = Reg(UInt(2 bits)) // log2 max(EMUL, 1)
        val word = Reg(UInt(5 bits))
        val uopId = Reg(Decode.UOP_ID())
        when(walker.io.start) { word := 0 }
        when(sampled) {
          val o = strideRead.data(wLog2 - 1 downto 0).asUInt
          val eew = sizeOf(uop)
          val bytes = (((vcs.vl.resize(tw) * (nf.resize(4) + 1)).resize(tw)) << eew).resize(tw)
          // A base misaligned to EEW goes element-wise, where the first element raises the misaligned trap
          on := candidate && (o & ((U(1, wLog2 + 1 bits) << eew) - 1).resize(wLog2)) === 0
          fields := nf.resize(4) + 1
          size := eew
          offset := o
          total := bytes
          words := (((o.resize(tw) + bytes - 1) >> wLog2) + 1).resized
          groups := ((vcs.vl.resize(tw) + ((U(wBytes, tw bits) >> eew) - 1)) >> (U(wLog2, 3 bits) - eew.resize(3))).resized
          vl := vcs.vl
          vd := uop(Const.rdRange).asUInt
          val log2 = dataLog2Of(uop)
          stride := (log2 <= S(0)) ? U(0, 2 bits) | log2.asUInt.resize(2)
        }
        val data = on && word < words
        when(on && seq.fire) { word := word + 1 }
        // With clock gating, a buffer word is clocked only when a response fills it
        val bufferWrite = asicOpt generate Vec.fill(slots)(Bool())
        val buffer = Vec.tabulate(slots)(i => VectorClockGate(asicOpt, bufferWrite(i))(Reg(Bits(wBytes * 8 bits))))
        val filled = Reg(UInt(5 bits)) // words received, in order
        when(walker.io.start) { filled := 0 }

        // Field writer: VRF word `group` of field `field` takes byte j from stream byte
        // offset + W * nf * group + nf * EEW * (j / EEW) + field * EEW + j mod EEW
        val writer = new Area {
          val field = Reg(UInt(3 bits))
          val group = Reg(UInt(5 bits))
          val base = Reg(UInt(tw bits)) // offset + W * nf * group
          val sel = Vec.fill(wBytes)(Reg(UInt(sw bits)))
          val groupBytes = (fields << wLog2).resize(tw)
          def lane(j : Int) : UInt = ((((U(j, 5 bits) >> size).resize(tw) * fields).resize(tw) << size).resize(tw) |
            (U(j, tw bits) & ((U(1, tw bits) << size).resize(tw) - 1))).resized
          val end = ((base + groupBytes) < (offset.resize(tw) + total)) ? (base + groupBytes) | (offset.resize(tw) + total)
          val ready = (filled.resize(tw) << wLog2) >= end
          val pending = on && group < groups
          val dValid = RegInit(False)
          val dAddress = Reg(UInt(vrf.p.addressWidth bits))
          val dData = Reg(Bits(wBytes * 8 bits))
          val dMask = Reg(Bits(wBytes bits))
          val free = Bool()
          val drain = dValid && free
          val fire = pending && ready && (!dValid || drain)
          val bytes = Vec(buffer.flatMap(_.subdivideIn(8 bits)))
          when(drain) { dValid := False }
          when(fire) {
            dValid := True
            dData := Cat((0 until wBytes).map(j => bytes(sel(j))))
            val first = (group.resize(tw) << (U(wLog2, 3 bits) - size.resize(3))).resize(tw)
            dMask := Cat((0 until wBytes).map(j => (first + (U(j, tw bits) >> size)) < vl.resize(tw)))
            val reg = (vd.resize(6) + (field.resize(6) << stride)).resize(5)
            dAddress := ((reg.resize(vrf.p.addressWidth) << vrf.p.beatWidth) + group.resize(vrf.p.addressWidth)).resized
            when(field === fields - 1) {
              field := 0
              group := group + 1
              base := base + groupBytes
              for (j <- 0 until wBytes) sel(j) := (base + groupBytes + lane(j)).resized
            } otherwise {
              field := field + 1
              for (j <- 0 until wBytes) sel(j) := sel(j) + (U(1, sw bits) << size).resized
            }
          }
          when(sampled) {
            field := 0
            group := 0
            base := strideRead.data(wLog2 - 1 downto 0).asUInt.resized
          }
          // Lanes need fields and size: start them a cycle after the sample, before the first word can arrive
          val init = RegNext(sampled) init(False)
          when(init) { for (j <- 0 until wBytes) sel(j) := (offset.resize(tw) + lane(j)).resized }
          when(walker.io.start) { dValid := False }
          val busy = pending || dValid
        }
      }

      val descriptor = VectorMemoryDescriptor(vcs.vstartWidth, split, beats, dlen / 8, memoryCheck, segmentBeats)
      if (split) descriptor.half := walker.io.half
      descriptor.index := walker.io.index
      descriptor.field := walker.io.field
      descriptor.last := walker.io.last
      descriptor.access := walker.io.any // otherwise a single finish micro-op
      if (beats) {
        // Bytes of the chunk's elements, and the rotation from VRF byte p(i) to memory lane q(i) of its first element
        val size = sizeOf(seq.uop)
        val active = walker.io.chunkActive
        descriptor.beats.enable := beat.chunk
        descriptor.beats.mask := size.mux(
          0 -> active,
          1 -> Cat((0 until dlen / 8).map(p => active(p >> 1))),
          default -> Cat((0 until dlen / 8).map(p => active(p >> 2))))
        // Words wider than 8 bytes also pack EEW-64 elements
        if (lsuBytes > 8) when(size === 3) { descriptor.beats.mask := Cat((0 until dlen / 8).map(p => active(p >> 3))) }
        val p0 = (walker.io.index << size).resize(log2Up(dlen / 8))
        val q0 = (stride(log2Up(lsuBytes) - 1 downto 0).asUInt + p0).resize(log2Up(lsuBytes))
        descriptor.beats.rotate := p0 - q0.resize(log2Up(dlen / 8))
      }
      if (segmentBeats) {
        val sg = segment
        descriptor.segment.enable := sg.on
        descriptor.segment.word := sg.word
        when(sg.on) {
          val lo = (sg.word === 0) ? sg.offset | U(0, sg.wLog2 bits)
          val hi = (sg.word === sg.words - 1) ? (sg.offset.resize(sg.tw) + sg.total - 1).resize(sg.wLog2) | U(sg.wBytes - 1, sg.wLog2 bits)
          descriptor.index := 0
          descriptor.field := 0
          descriptor.access := sg.data
          descriptor.last := !sg.data
          seq.last := !sg.data
          descriptor.beats.enable := sg.data
          descriptor.beats.mask := Cat((0 until sg.wBytes).map(k => U(k, sg.wLog2 bits) >= lo && U(k, sg.wLog2 bits) <= hi))
          descriptor.beats.rotate := 0
        }
      }
      if (memoryCheck) {
        descriptor.check.enable := check.sending
        descriptor.check.verified := check.passed
        when(check.sending) {
          // The decoupled check is the whole instruction: it commits and leaves the transfer to the engine
          if (memoryDecoupled) seq.ready := !check.statePending && !engine.slots.full else seq.ready := !check.statePending
          seq.last := Bool(memoryDecoupled)
          descriptor.access := True
          descriptor.last := Bool(memoryDecoupled)
          if (beats) descriptor.beats.enable := False
        }
        when(check.issued && !check.passed) { seq.ready := False }
        // Other vector memory instructions start once the engine is idle
        if (memoryDecoupled) when(seq.first && !check.sending && engineHolds.busy) { seq.ready := False }
      }
      elp.ctrl(0).up(DESCRIPTOR) := descriptor

      // Store data: read the element's word one stage before the LSU captures it; the response holds over freezes
      val read = new layer.Execute(-1) {
        val index = apply(DESCRIPTOR).index
        val field = apply(DESCRIPTOR).field
        val size = dataSize(Decode.UOP)
        val offset = groupOffset(index, size)
        val fieldTerm = (field.resize(XLEN) << size).resize(XLEN)
        val term = UInt(XLEN bits)
        term := ((index * (fieldsOf(Decode.UOP).resize(4) + 1) + field).resize(XLEN) << size).resized
        when(strided(Decode.UOP)) { term := ((index * stride.asUInt).resize(XLEN) + fieldTerm).resized }
        when(indexed(Decode.UOP)) { term := fieldTerm }
        val OFFSET = insert(term)
        indexRead.valid := !elp.isFreezed() && isValid && MEM && indexed(Decode.UOP)
        indexRead.payload := wordOf(Decode.UOP(Const.rs2Range).asUInt, groupOffset(index, sizeOf(Decode.UOP)))
        storeRead.valid := !elp.isFreezed()
        storeRead.payload := wordOf(fieldReg(Decode.UOP, field), offset)
        // On the shared port, only real stores read data. An indexed micro-op reads its index first, in a cycle
        // of its own that holds the pipeline, and carries it to the issue stage. The index read may happen while
        // the issue stage is frozen, so the issue stage must not take it from the port.
        val shared = sharedReadPort generate new Area {
          val store = Decode.UOP(5)
          val real = isValid && MEM && (if (memoryCheck) !apply(DESCRIPTOR).check.enable else True)
          val indexTaken = RegInit(False)
          val indexFirst = real && indexed(Decode.UOP) && !indexTaken
          elp.freezeWhen(indexFirst)
          indexRead.valid.allowOverride := indexFirst
          storeRead.valid.allowOverride := !elp.isFreezed() && real && store
          when(!elp.isFreezed() || !isValid) { indexTaken := False }
          when(indexFirst && side.indexGrant) { indexTaken := True }
          val INDEX_WORD = insert(side.indexRsp)
        }
      }

      val issue = new layer.Execute(0) {
        val d = apply(DESCRIPTOR)
        val size = dataSize(Decode.UOP)
        val offset = groupOffset(d.index, size)
        val illegal = e0.legality.illegal
        val word = storeRsp
        port.cmd.valid := isValid && MEM
        val indexOffset = groupOffset(d.index, sizeOf(Decode.UOP))
        val indexWord = (if (sharedReadPort) apply(read.shared.INDEX_WORD) else indexRsp) >> (indexOffset.resize(log2Up(vrf.p.beatBytes)) << 3)
        val indexElement = if (elen == 64 && XLEN.get == 64) sizeOf(Decode.UOP).mux(
          U(0) -> indexWord(7 downto 0).asUInt.resize(XLEN),
          U(1) -> indexWord(15 downto 0).asUInt.resize(XLEN),
          U(2) -> indexWord(31 downto 0).asUInt.resize(XLEN),
          default -> indexWord(63 downto 0).asUInt.resize(XLEN))
        else sizeOf(Decode.UOP).mux(
          U(0) -> indexWord(7 downto 0).asUInt.resize(XLEN),
          U(1) -> indexWord(15 downto 0).asUInt.resize(XLEN),
          default -> indexWord(31 downto 0).asUInt.resize(XLEN))
        if (split) {
          // The upper word of a split element is at A + 4 and in bytes 4-7 of its VRF word
          val upper = U(d.half) << 2
          port.cmd.address := (up(elp(IntRegFile, RS1)).asUInt + apply(read.OFFSET) + (indexed(Decode.UOP) ? indexElement | U(0, XLEN bits)) + upper).resized
          port.cmd.size := ((size === 3) ? U(2, 2 bits) | size).resized
          port.cmd.storeData := (word >> ((offset.resize(log2Up(vrf.p.beatBytes)) | upper.resized) << 3)).resize(lsuBytes * 8)
          port.cmd.wide := size === 3 && !d.half
        } else {
          port.cmd.address := (up(elp(IntRegFile, RS1)).asUInt + apply(read.OFFSET) + (indexed(Decode.UOP) ? indexElement | U(0, XLEN bits))).resized
          port.cmd.size := size.resized
          port.cmd.storeData := (word >> (offset.resize(log2Up(vrf.p.beatBytes)) << 3)).resize(lsuBytes * 8)
        }
        if (beats) {
          port.cmd.beats.enable := d.beats.enable
          port.cmd.beats.mask := d.beats.mask.rotateRight(d.beats.rotate << 0).resize(lsuBytes)
          when(d.beats.enable) {
            port.cmd.address := ((up(elp(IntRegFile, RS1)).asUInt + apply(read.OFFSET)) & ~U(lsuBytes - 1, XLEN bits)).resized
            port.cmd.size := U(log2Up(lsuBytes), widthOf(port.cmd.size) bits)
            port.cmd.storeData := word.rotateRight(d.beats.rotate << 3).resize(lsuBytes * 8)
          }
        }
        if (segmentBeats) when(d.segment.enable && d.beats.enable) {
          port.cmd.address := ((up(elp(IntRegFile, RS1)).asUInt & ~U(lsuBytes - 1, XLEN bits)) + (d.segment.word.resize(XLEN) << log2Up(lsuBytes))).resized
        }
        port.cmd.access := d.access && !illegal // an illegal micro-op only carries its trap
        if (memoryCheck) {
          val range = new VectorMemoryRange(XLEN.get, vlen, vcs.vlWidth, vcs.vstartWidth)
          range.io.uop := Decode.UOP
          range.io.base := up(elp(IntRegFile, RS1)).asUInt
          range.io.vl := vcs.vl
          range.io.vstart := vcs.vstart
          port.cmd.check.enable := d.check.enable
          port.cmd.check.lastAddress := range.io.last
          port.cmd.check.invalid := range.io.invalid
          when(d.check.enable) {
            port.cmd.address := range.io.lo
            port.cmd.size := 0
            port.cmd.access := !illegal
            if (split) port.cmd.wide := False
            if (beats) port.cmd.beats.enable := False
          }
        }
        port.cmd.last := d.last || illegal
        val ILLEGAL = insert(illegal)
      }

      val complete = new layer.Execute(lsu.timingParameter.ctrlAt) {
        val d = apply(DESCRIPTOR)
        val size = dataSize(Decode.UOP)
        val offset = groupOffset(d.index, size)
        val rsp = port.rsp
        val legal = !apply(issue.ILLEGAL)

        val write = Flow(VrfWriteCmd(vrf.p))
        write.valid := rsp.valid && rsp.access && rsp.load && !rsp.trap.valid && (if (memoryCheck) !rsp.check.enable else True)
        write.address := wordOf(fieldReg(Decode.UOP, d.field), offset)
        write.data := size.mux(
          U(0) -> (rsp.data(7 downto 0) #* (dlen / 8)),
          U(1) -> (rsp.data(15 downto 0) #* (dlen / 16)),
          default -> (rsp.data(31 downto 0) #* (dlen / 32))
        )
        val bytes = size.mux(U(0) -> B"0001", U(1) -> B"0011", default -> B"1111")
        write.mask := (bytes.resize(vrf.p.beatBytes) << offset.resize(log2Up(vrf.p.beatBytes))).resize(vrf.p.beatBytes)
        // 8-byte elements: one LSU word, or with a 32-bit LSU the held low word and the upper half's word
        if (elen == 64) when(size === 3) {
          write.mask := (if (dlen == 64) B(0xff, vrf.p.beatBytes bits)
            else (B(0xff, 8 bits).resize(vrf.p.beatBytes) << offset.resize(log2Up(vrf.p.beatBytes))).resize(vrf.p.beatBytes))
        }
        if (elen == 64 && !split) when(size === 3) { write.data := (if (dlen == 64) rsp.data(63 downto 0) else rsp.data(63 downto 0) #* (dlen / 64)) }
        val low = split generate Reg(Bits(32 bits))
        if (split) {
          when(rsp.valid && rsp.load && !d.half) { low := rsp.data(31 downto 0) }
          when(size === 3) {
            write.valid clearWhen(!d.half)
            write.data := rsp.data(31 downto 0) ## low
          }
        }

        // A beat writes the chunk's bytes, rotated from the aligned memory word (doubled when narrower than a VRF word)
        if (beats) when(d.beats.enable) {
          val doubled = (dlen / (lsuBytes * 8)) match { case 1 => rsp.raw; case 2 => rsp.raw ## rsp.raw; case n => rsp.raw #* n }
          write.data := doubled.rotateLeft(d.beats.rotate << 3)
          write.mask := d.beats.mask
        }

        // Segment words go to the buffer; the closing micro-op holds here until every field word is written
        val segmentWords = segmentBeats generate new Area {
          val sg = segment
          val word = rsp.valid && rsp.access && rsp.load && !rsp.trap.valid && d.segment.enable
          when(d.segment.enable) { write.valid := False }
          when(word) {
            sg.buffer(d.segment.word) := rsp.raw
            sg.filled := d.segment.word + 1
            sg.uopId := rsp.uopId
          }
          if (asicOpt) for (i <- 0 until sg.slots) sg.bufferWrite(i) := word && d.segment.word === i
          // A failed word retries the instruction: drop the fields not yet written
          when(rsp.valid && rsp.trap.valid && d.segment.enable) { sg.on := False; sg.writer.dValid := False }
          when(rsp.valid && rsp.last && d.segment.enable && !rsp.trap.valid) { sg.on := False }
          val closing = isValid && MEM && d.segment.enable && !d.access
          elp.freezeWhen(closing && legal && sg.writer.busy)
          // The load write port has no other user while a segment runs: the engine is idle and the words write nothing
          sg.writer.free := (if (loadWritePort) True else !(arithmetic.io.write.valid || element.io.write.valid))
          when(sg.writer.drain) {
            write.valid := True
            write.address := sg.writer.dAddress
            write.data := sg.writer.dData
            write.mask := sg.writer.dMask
          }
        }

        // Any element trap restarts at that element (norm:vector_ls_vstart); the last one completes the instruction
        if (memoryCheck) when(rsp.valid && legal && rsp.check.enable) {
          if (memoryDecoupled) check.issued := False else check.passed := !rsp.trap.valid // a decoupled check ends its instruction
          when(rsp.check.slow) { check.slow := True }
          assert(!vcs.configWrite.valid && (!vcs.vstartWrite.valid || Bool(memoryDecoupled) && !rsp.trap.valid), "vector range check changed vector state")
          assert(!apply(lsu.logic.l1.SEL) && !apply(lsu.logic.onPma.IO), "vector range check accessed memory")
          if (lsu.logic.withStoreBuffer) assert(!lsu.logic.storeBuffer.push.valid, "vector range check pushed a store")
          assert(!rsp.trap.valid || !rsp.trap.exception && rsp.trap.code === TrapReason.REDO, "vector range check raised a non-REDO trap")
        }
        when(rsp.valid && legal && (if (memoryCheck) !rsp.check.enable else True)) {
          val refill = !rsp.trap.exception && rsp.trap.code === TrapReason.MMU_REFILL
          val arm = rsp.trap.valid && faultOnlyFirst(Decode.UOP) && d.index =/= 0 && (rsp.trap.exception || refill) &&
            (if (beats) !d.beats.enable else True)
          if (beats) beat.refill := rsp.trap.valid && refill && d.beats.enable
          armed := arm
          when(rsp.trap.valid && !rsp.trap.exception && rsp.trap.code === TrapReason.DEBUG_TRIGGER) {
            triggerPending := True
            triggerAddress := lsu.logic.onCtrl(lsu.logic.vector.ELEMENT).address.resized
          }
          when(rsp.trap.valid) {
            vcs.vstartWrite.valid := True
            vcs.vstartWrite.payload := d.index
            trimIndex := d.index
            val retry = !rsp.trap.exception && (rsp.trap.code === TrapReason.REDO || refill)
            resume := retry || arm
            if (beats) when(rsp.fallback) { beat.elementwise := True }
            // A retry continues at the faulting field; an architectural trap restarts the element from its first field
            resumeField := retry ? d.field | U(0, 3 bits)
          } elsewhen(rsp.last) {
            if (memoryCheck) check.slow := False
            vcs.vstartWrite.valid := True
            vcs.vstartWrite.payload := 0
            resume := False
            resumeField := 0
            if (beats) beat.elementwise := False
            // norm:vector_ff_op: vl := index of the faulting element, vtype unchanged
            when(trim) {
              vcs.configWrite.valid := True
              vcs.configWrite.vl := trimIndex.resized
              vcs.configWrite.vtype := vcs.vtype
              trim := False
            }
          }
        }
        // A clean decoupled check commits the instruction and records its transfer
        val commit = memoryDecoupled generate new Area {
          val uop = Decode.UOP
          val c = engine.commit
          val bw = widthOf(c.startByte)
          val eew = sizeOf(uop)
          val nf = uop(31 downto 29).asUInt
          val span = UInt(5 bits)
          span := groupSize(dataLog2Of(uop).resize(4)).resized
          when(whole(uop)) { span := nf.resize(5) + 1 }
          when(maskMemory(uop)) { span := 1 }
          val group = ((((U(1, 33 bits) << span) - 1).resize(32)) << uop(Const.rdRange).asUInt).resize(32).asBits
          c.valid := rsp.valid && legal && rsp.check.enable && !rsp.trap.valid
          c.store := uop(5)
          c.size := eew
          c.masked := !uop(25)
          c.vd := uop(Const.rdRange).asUInt
          c.startByte := (check.sampledStart.resize(bw + 3) << eew).resized
          c.endByte := (check.sampledVl.resize(bw + 3) << eew).resized
          when(maskMemory(uop)) { c.endByte := ((check.sampledVl.resize(bw + 3) + 7) >> 3).resized }
          when(whole(uop)) { c.endByte := ((nf.resize(bw + 3) + 1) << log2Up(vlen / 8)).resized }
          c.virtual := lsu.logic.onCtrl(lsu.logic.vector.ELEMENT).address
          c.pc := apply(Global.PC)
          c.page0 := (rsp.check.physical >> 12).resized
          c.page1 := (rsp.check.lastPhysical >> 12).resized
          c.writes := uop(5) ? B(0, 32 bits) | group
          c.reads := (uop(5) ? group | B(0, 32 bits)) | (uop(25) ? B(0, 32 bits) | B(1, 32 bits))
          c.snapshot := e0.queue.q.tags.live & ~e0.queue.q.tags.completed
          c.storeBuffer := (enginePort.storeBuffer.occupancy + U(enginePort.storeBuffer.push).resized - U(enginePort.storeBuffer.free).resized).resized
          when(c.valid) {
            vcs.vstartWrite.valid := True
            vcs.vstartWrite.payload := 0
            vcs.setDirty := True
            check.slow := False
          }
          val slowRefill = rsp.valid && legal && rsp.check.enable && rsp.trap.valid && rsp.check.refill // TLB-miss slow passes
        }
        if (memoryCheck) when(rsp.valid && legal && d.check.verified && !rsp.check.enable) {
          assert(!rsp.trap.valid || !rsp.trap.exception && rsp.trap.code === TrapReason.REDO, "checked vector transfer raised a non-REDO trap")
          if (beats) assert(!rsp.fallback, "checked vector transfer failed its range proof")
        }
        when(write.valid) {
          loadVrfWrite := write
        }
        if (!loadWritePort) assert(!(write.valid && (arithmetic.io.write.valid || element.io.write.valid)), "VRF write port requested by a vector unit and a load")
        // Unit writes cannot wait: a load that may write holds at this stage while a unit writes
        val unitWrite = memoryOverlap generate (arithmetic.io.write.valid || element.io.write.valid)
        val conflict = memoryOverlap generate (isValid && MEM && !Decode.UOP(5) && unitWrite && (if (memoryCheck) !apply(DESCRIPTOR).check.enable else True) && Bool(!loadWritePort))
        if (memoryOverlap) {
          elp.freezeWhen(conflict)
          loadWrite := write.valid
        }
      }
    }
    // Engine inputs: queue tags, VRF ports (store reads, load writes in free cycles), dispatch holds and counters
    val engineLink = memoryDecoupled generate new Area {
      val q = e0.queue.q
      engine.tags.live := q.tags.live
      engine.tags.completed := q.tags.completed
      engine.tags.writes := q.tags.writes
      engine.tags.reads := q.tags.reads
      engine.v0 := vrf.io.v0
      engine.lsuHeld := lsu.logic.onAddress0.engine.req.held
      if (sharedReadPort) {
        side.engine := engine.reads(0).cmd
        engine.reads(0).rsp := vrf.io.reads(3).rsp
        engine.readBlocked := side.scalar.valid
      } else {
        engine.readBlocked := False
        engine.reads(0).rsp := vrf.io.reads(storePort).rsp
        engine.reads(1).rsp := vrf.io.reads(indexPort).rsp
        // The slow path waits for an idle engine, so the engine owns both memory read ports while busy
        when(engine.slots.busy) {
          vrf.io.reads(storePort).cmd := engine.reads(0).cmd
          vrf.io.reads(indexPort).cmd := engine.reads(1).cmd
        }
      }
      val unitWrite = arithmetic.io.write.valid || element.io.write.valid
      engine.writeFree := (if (loadWritePort) True else !unitWrite) && !memory.complete.write.valid
      when(engine.write.valid) { loadVrfWrite := engine.write }
      loadWrite.allowOverride := memory.complete.write.valid || engine.write.valid

      q.engine.live := engine.live
      q.engine.done := engine.completion.done
      q.engine.writes := engine.writes
      q.engine.reads := engine.readsHeld
      q.push.engine := engine.live & ~engine.completion.done

      // Stages after the insert node; the insert node itself is the oldest candidate, seen through the sequencer port
      val checking = (1 to elp.executeAt + lsu.timingParameter.ctrlAt).map(i =>
        elp.ctrl(i).isValid && elp.ctrl(i)(dp.SEQUENCED) && elp.ctrl(i)(DESCRIPTOR).check.enable).orR
      engineHolds.busy := engine.slots.busy || checking || memory.seq.valid && memory.check.sending
      engineHolds.scalarWait := engine.scalar.waiting
      val inFlight = CountOne((1 to elp.executeAt).map(i => elp.ctrl(i).isValid && elp.ctrl(i)(engineHolds.QUEUED)))
      engineHolds.credit := (q.count.resize(4) + q.executing.resize(4) + inFlight.resize(4)) < q.capacity && (q.count.resize(4) + inFlight.resize(4)) < q.depth
      assert(!(e0.sel && e0.queue.queued && q.full), "queued vector instruction found a full queue at E0")
      when(engine.slots.busy) { host[TrapPlugin].api.harts(0).holdPrivChange := True }

      // Simulation counters: TLB-miss slow passes, cycles a load word waits for the VRF write port
      val slowRefills = Reg(UInt(32 bits)) init(0) simPublic()
      val writeStalls = Reg(UInt(32 bits)) init(0) simPublic()
      when(memory.complete.commit.slowRefill) { slowRefills := slowRefills + 1 }
      when(engine.loads.count =/= 0 && !engine.writeFree) { writeStalls := writeStalls + 1 }
    }
    buildBefore.release()

    // Traps, debug entry, xRET and the vector CSR accesses wait until every accepted instruction completed
    if (e0.decoupled) {
      when(!e0.queue.q.idle) { host[TrapPlugin].api.harts(0).holdPrivChange := True }
      vcs.accessHold := !e0.queue.q.idle
    }

    // Simulation checks of the queue's ordering rules, and coverage events for the probe
    val queueChecks = e0.decoupled generate new Area {
      val q = e0.queue.q
      val hold = host[TrapPlugin].api.harts(0).holdPrivChange
      val trap = host[TrapPlugin].logic.harts(0).trap
      val fsm = trap.fsm
      val applies = List(fsm.TRAP_APPLY, fsm.XRET_APPLY) ++ Option(fsm.ENTER_DEBUG)
      assert(!(applies.map(fsm.isActive(_)).orR && !q.idle), "trap, debug entry or xRET applied while vector instructions are outstanding")
      assert(!(e0.queue.accept && e0.isCancel), "vector instruction accepted while cancelled")
      val unitStart = arithmetic.io.cmd.valid || element.io.cmd.valid
      val behind = if (overlapIssue) arithmetic.io.cmd.valid && q.pop && q.serial.behind else False
      assert(!(unitStart && !behind && (q.running || arithmetic.io.busy || element.io.busy)), "vector unit started while another instruction runs")
      if (overlapIssue) {
        assert(!(element.io.cmd.valid && arithmetic.io.busy), "vector element unit started while beat commands run")
        assert(!(arithmetic.io.done && q.running && arithmetic.io.doneTag =/= q.runningTag), "vector beat command completed out of order")
      }
      assert(!(q.done && !q.running && !(e0.sequencer.started && !e0.sequencer.completed)), "vector unit done without a running instruction")
      if (withMemory && !memoryOverlap) assert(!(memory.seq.fire && (if (memoryCheck) !memory.check.sending else True) && !q.idle), "vector memory micro-op issued while arithmetic is outstanding")
      val xret = !trap.pending.state.exception && trap.pending.state.code === TrapReason.PRIV_RET
      val events = Bits(8 bits)
      events(0) := q.full
      events(1) := e0.queue.accept && q.pop
      events(2) := e0.queue.accept && q.complete
      events(3) := e0.sel && e0.queue.queued && !e0.isReady && !q.full // frozen by another source
      events(4) := vcs.accessHalted
      events(5) := hold && fsm.isActive(fsm.TRAP_WAIT)
      events(6) := (if (fsm.ENTER_DEBUG_WAIT != null) hold && fsm.isActive(fsm.ENTER_DEBUG_WAIT) else False)
      events(7) := hold && fsm.isActive(fsm.COMPUTE) && xret
    }

    // Simulation checks of memory behind queued arithmetic, from the registers actually read and written
    val memoryChecks = (memoryOverlap && withMemory) generate new Area {
      val q = e0.queue.q
      val fp = memory.footprint
      def regOf(address : UInt) : UInt = (address >> vrf.p.beatWidth).resize(5)
      assert(!(memory.walker.io.start && !q.idle && !q.memory.clear(fp.reads, fp.writes)), "vector memory started over a hazard")
      // Memory work in flight: micro-ops being sequenced or anywhere up to the response
      val stages = (0 to lsu.timingParameter.ctrlAt).map(i => elp.execute(i).isValid && elp.execute(i)(MEM) && (if (memoryCheck) !elp.execute(i)(DESCRIPTOR).check.enable else True)).orR
      val busy = memory.seq.valid && !memory.seq.first && (if (memoryCheck) memory.check.dataIssued else True) || stages
      assert(!(e0.queue.accept && busy), "vector instruction accepted while a vector memory instruction runs")
      // Live tags: accepted, not completed. A load write forbids that register to every live (older) tag.
      val live = Vec.fill(q.tagCount)(RegInit(False))
      val forbidden = Vec.fill(q.tagCount)(Reg(Bits(32 bits)))
      val load = memory.complete.write
      val loadReg = regOf(load.address)
      for (i <- 0 until q.tagCount) {
        when(load.valid && live(i)) { forbidden(i)(loadReg) := True }
        when(q.complete && q.runningTag === i) { live(i) := False }
        when(q.push.valid && q.push.tag === i) { live(i) := True; forbidden(i) := 0 }
      }
      assert(!(load.valid && ((q.memory.pendingWrites | q.memory.pendingReads) >> loadReg).lsb),
        "vector load write into a register outstanding arithmetic uses")
      // Unit operand reads and writes after the load write, by owner
      val inElement = element.io.busy
      val issueTag = arithmetic.lifecycle.issueTag.pull()
      val readTag = inElement ? q.runningTag | issueTag
      for (i <- 0 until 3) {
        val r = vrf.io.reads(i).cmd
        assert(!(q.running && r.valid && forbidden(readTag)(regOf(r.payload))), s"vector unit read port $i after a younger load wrote it")
      }
      // v0 is used at issue and, for mask scans, in X1; the drain event is the X1 cycle of the final issue
      def usesForbiddenV0(tag : UInt) : Bool = q.memory.reads(tag)(0) && forbidden(tag)(0)
      val issuing = arithmetic.running.pull() && arithmetic.issueFire.pull()
      assert(!(q.running && (inElement ? usesForbiddenV0(q.runningTag) | issuing && usesForbiddenV0(issueTag))),
        "vector unit used v0 after a younger load wrote it")
      assert(!(q.running && arithmetic.io.drained.valid && usesForbiddenV0(arithmetic.io.drained.payload)),
        "vector unit used v0 in X1 after a younger load wrote it")
      val writeTag = inElement ? q.runningTag | arithmetic.io.writeTag
      val unitWrite = inElement ? element.io.write | arithmetic.io.write
      assert(!(q.running && unitWrite.valid && forbidden(writeTag)(regOf(unitWrite.payload.address))), "vector unit wrote a register after a younger load")
      // Store data and index reads of real micro-ops never read a register outstanding arithmetic still writes
      val read = memory.read
      val storeData = read.isValid && read(MEM) && read(Decode.UOP)(5) && storeRead.valid && (if (memoryCheck) !read(DESCRIPTOR).check.enable else True)
      assert(!(storeData && (q.memory.pendingWrites >> regOf(storeRead.payload)).lsb), "vector store data read before its producer completed")
      assert(!(indexRead.valid && (q.memory.pendingWrites >> regOf(indexRead.payload)).lsb), "vector index read before its producer completed")
    }

    // Interrupts and debug halts wait until the retried instruction commits or traps
    val interruptHold = withMemory generate new Area {
      val tp = host[TrapPlugin]
      val pp = host[PrivilegedPlugin]
      def clear() : Unit = {
        if (memoryCheck) memory.check.slow := False
        memory.resume := False
        memory.resumeField := 0
        memory.armed := False
        memory.trim := False
        memory.triggerPending := False
        if (beats) {
          memory.beat.elementwise := False
          memory.beat.refill := False
        }
      }
      when(tp.api.harts(0).rvTrap) { clear() }
      if (pp.p.withDebug) {
        val fsm = tp.logic.harts(0).trap.fsm
        when(fsm.isActive(fsm.ENTER_DEBUG)) { clear() }
      }
      when(memory.resume) { pp.inhibateInterrupts(0) }
      if (memoryCheck) {
        val clearing = tp.api.harts(0).rvTrap || (if (pp.p.withDebug) tp.logic.harts(0).trap.fsm.isActive(tp.logic.harts(0).trap.fsm.ENTER_DEBUG) else False)
        val checkResponse = memory.port.rsp.valid && memory.port.rsp.check.enable && !memory.complete(memory.issue.ILLEGAL)
        val checkOnly = RegNext(checkResponse && !clearing) init(False)
        val state = memory.trim ## memory.armed ## memory.trimIndex ## memory.resume ## memory.resumeField ## memory.triggerPending ## memory.triggerAddress
        val previous = RegNext(state)
        when(checkOnly) { assert(state === previous, "vector range check changed restart or trim state") }
      }
    }

    if (withMemory && host[PrivilegedPlugin].p.debugTriggers > 0) {
      val hart = host[TrapPlugin].logic.harts(0)
      hart.trap.fsm.TRAP_TVAL.whenIsActiveWithPriority(1) {
        when(memory.triggerPending) { hart.crsPorts.write.data := memory.triggerAddress.asBits }
      }
    }

    // Fault-only-first: an armed element's exception, from the LSU or the page walker, refetches the instruction
    val trimControl = withMemory generate new Area {
      val trap = host[TrapPlugin].logic.harts(0).trap
      val fsm = trap.fsm
      def convert() : Unit = {
        trap.pending.state.exception := False
        host[TrapPlugin].api.harts(0).redo := True
        memory.armed := False
        memory.trim := True
        fsm.goto(fsm.JUMP)
      }
      fsm.COMPUTE.whenIsActiveWithPriority(1) {
        when(memory.armed && trap.pending.state.exception) {
          fsm.jumpOffset := 0 // exception codes alias TrapReason.NEXT and others
          convert()
        }
      }
      if (fsm.ATS_RSP != null) fsm.ATS_RSP.whenIsActiveWithPriority(1) {
        val rsp = fsm.atsPorts.refill.rsp
        when(memory.armed && rsp.valid && (rsp.pageFault || rsp.accessFault)) {
          rsp.ready := True
          convert()
        }
        // The walk of a beat failed: refetch, and the element-wise retry raises the fault or trim of its element
        if (beats) when(memory.beat.refill && rsp.valid && (rsp.pageFault || rsp.accessFault)) {
          rsp.ready := True
          trap.pending.state.exception := False
          host[TrapPlugin].api.harts(0).redo := True
          memory.beat.elementwise := True
          memory.beat.refill := False
          fsm.goto(fsm.JUMP)
        }
      }
    }

    // Simulation taps for the probe
    val whitebox = new Area {
      val fire = CombInit(e0.fire).simPublic()
      val uopId = CombInit(e0(Decode.UOP_ID)).simPublic()
      val memoryIssue = CombInit(e0.fire && e0(MEM) && (if (memoryCheck && withMemory) !e0(DESCRIPTOR).check.enable else True)).simPublic()
      val memoryComplete = (if (withMemory) CombInit(memory.port.rsp.valid) else False).simPublic()
      val memoryUopId = (if (segmentBeats) CombInit(memory.segment.writer.drain ? memory.segment.uopId | memory.port.rsp.uopId)
        else if (withMemory) CombInit(memory.port.rsp.uopId) else U(0, Decode.UOP_ID_WIDTH bits)).simPublic()
      // The VRF write of this cycle is a load's; with memoryOverlap a unit may write beside a memory response
      val memoryWrite = memoryOverlap generate CombInit(if (withMemory) loadWrite else False).simPublic()
      val configValid = CombInit(vcs.configWrite.valid).simPublic()
      val configVl = CombInit(vcs.configWrite.vl).simPublic()
      val configVtype = CombInit(vtypeBits(vcs.configWrite.vtype)).simPublic()
      val vstartValid = CombInit(vcs.vstartWrite.valid).simPublic()
      val vstartValue = CombInit(vcs.vstartWrite.payload).simPublic()
      val vrfWriteValid = CombInit(vrf.io.writeEvent.valid && !vrf.io.initHold).simPublic()
      val vrfWriteAddress = CombInit(vrf.io.writeEvent.address).simPublic()
      val vrfWriteData = CombInit(vrf.io.writeEvent.data).simPublic()
      val vrfWriteMask = CombInit(vrf.io.writeEvent.mask).simPublic()
      // The load write port: every load write when present, beside the unit write of the same cycle
      val loadPortValid = loadWritePort generate CombInit(vrf.io.loadWriteEvent.valid).simPublic()
      val loadPortAddress = loadWritePort generate CombInit(vrf.io.loadWriteEvent.address).simPublic()
      val loadPortData = loadWritePort generate CombInit(vrf.io.loadWriteEvent.data).simPublic()
      val loadPortMask = loadWritePort generate CombInit(vrf.io.loadWriteEvent.mask).simPublic()

      val vs = CombInit(vcs.vs).simPublic()
      // The E0 uop that sets VS Dirty and always commits afterwards (memory uops may trap instead)
      val vsDirtyUop = noFence generate CombInit(e0.sel && !e0.legality.illegal && !e0(MEM)).simPublic()
      val vstart = CombInit(vcs.vstart).simPublic()
      val vxrm = CombInit(vcs.vxrm).simPublic()
      val vxsat = CombInit(vcs.vxsat).simPublic()
      val vxsatSet = CombInit(vcs.vxsatSet).simPublic()
      // Accepted instructions: accept (with the tag it gets), the running one, its completion, and nothing outstanding
      val queueAccept = e0.decoupled generate CombInit(e0.queue.accept).simPublic()
      val queueAcceptTag = e0.decoupled generate CombInit(e0.queue.q.nextTag).simPublic()
      val queueRunning = e0.decoupled generate CombInit(e0.queue.q.running).simPublic()
      val queueRunningTag = e0.decoupled generate CombInit(e0.queue.q.runningTag).simPublic()
      // The instruction whose result vrfWrite carries; with overlap a younger beat command may write before the oldest completes
      val queueWriteTag = e0.decoupled generate CombInit(if (overlapIssue) (arithmetic.io.write.valid ? arithmetic.io.writeTag | e0.queue.q.runningTag)
        else e0.queue.q.runningTag).simPublic()
      val queueComplete = e0.decoupled generate CombInit(e0.queue.q.complete).simPublic()
      val queueIdle = e0.decoupled generate CombInit(e0.queue.q.idle).simPublic()
      val queueEvents = e0.decoupled generate CombInit(queueChecks.events).simPublic()
      // Memory engine: commits by slot, completed accesses with their data, load words and finished transfers
      val engineTaps = memoryDecoupled generate new Area {
        val commit = CombInit(engine.commit.valid).simPublic()
        val commitSlot = CombInit(engine.slots.pushPtr).simPublic()
        val commitDirty = CombInit(vcs.setDirty).simPublic()
        val storeBroadcast = CombInit(lsu.logic.onWb.storeBroadcast && lsu.logic.onWb(lsu.logic.vengine.FROM_ENGINE)).simPublic()
        val access = CombInit(engine.result.consumed).simPublic()
        val accessSlot = CombInit(engine.replay.rsp.slot).simPublic()
        val accessStore = CombInit(engine.replay.rsp.store).simPublic()
        val accessAddress = CombInit(engine.replay.rsp.address).simPublic()
        val accessMask = CombInit(engine.replay.rsp.mask).simPublic()
        val accessData = CombInit(engine.replay.rsp.store ? engine.replay.data(engine.replay.at(engine.replay.head)) | enginePort.rsp.data).simPublic()
        val write = CombInit(engine.write.valid).simPublic()
        val writeSlot = CombInit(engine.loads.buffer(engine.loads.rdPtr).slot).simPublic()
        val done = CombInit(engine.completion.finished).simPublic()
        val doneSlot = CombInit(engine.completion.k).simPublic()
        val busy = CombInit(engine.slots.busy).simPublic()
        val error = CombInit(engine.result.error).simPublic()
      }

      val trap = host[TrapPlugin].logic.harts(0).trap
      val trapEpc = CombInit(trap.pending.pc).simPublic()
      val trapTval = CombInit(trap.fsm.buffer.trap.tval).simPublic()
      if (withMemory) when(memory.triggerPending) { trapTval := memory.triggerAddress.asBits.resized }
    }

    val synchronousChecks = (scalarUnfenced && withMemory) generate new Area {
      val stages = (0 to lsu.timingParameter.ctrlAt).map(i => elp.execute(i).isValid && elp.execute(i)(MEM)).orR
      val memoryBusy = memory.seq.valid && !memory.seq.first || stages
      assert(!(e0.sequencer.unitStarts && memoryBusy), "synchronous vector unit started while vector memory runs")
      if (scalarSources) e0.queue.sources.memoryQuiet := !memoryBusy
    }
    if (scalarSources && !withMemory) e0.queue.sources.memoryQuiet := True

  }

  // Architectural vtype value: vill at bit XLEN-1
  def vtypeBits(t : VType) : Bits = {
    val r = B(0, XLEN bits)
    r(XLEN - 1) := t.vill
    r(7) := t.vma
    r(6) := t.vta
    r(5 downto 3) := t.vsew.asBits
    r(2 downto 0) := t.vlmul
    r
  }
}
