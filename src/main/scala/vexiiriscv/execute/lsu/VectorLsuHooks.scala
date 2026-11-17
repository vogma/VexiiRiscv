package vexiiriscv.execute.lsu

import spinal.core._
import spinal.lib._
import spinal.lib.misc.pipeline._
import vexiiriscv.Global
import vexiiriscv.decode.{Decode, DecoderService}
import vexiiriscv.execute.vector.{VectorCsrService, VectorLsuElement}
import vexiiriscv.misc.{AddressToMask, LsuTriggerBus, PrivilegedPlugin, Trap, TrapReason}
import vexiiriscv.riscv.{Const, Riscv}
import vexiiriscv.schedule.DispatchPlugin

// Element descriptors use the software LSU port and travel with its lane uop through the shared pipeline.
class VectorLsuHooks(lsu: LsuPlugin, frontend: AguFrontend, ds: DecoderService) extends Area {
  import AguPlugin._
  import Riscv._
  val layer = lsu.layer
  import lsu.timingParameter._
  require(addressAt == 0 && ctrlAt == wbAt, "vector elements require E0 address capture and control-stage writeback")
  lsu.vectorLsuLock.await()
  val port = lsu.vectorLsuPort
  val ELEMENT = Payload(VectorLsuElement(lsu.vectorSplit, lsu.vectorBeat, lsu.vectorWordWidth, lsu.vectorCheck))
  val DECODE_VECTOR = Payload(Bool())
  for (uop <- frontend.vectorOps) {
    layer(uop).mayFlushUpTo(ctrlAt).setCompletion(ctrlAt)
    layer(uop).dontFlushFrom(ctrlAt + 1)
    lsu.host[DispatchPlugin].fenceOlder(uop)
    ds.addMicroOpDecoding(uop, DECODE_VECTOR, True)
  }
  ds.addMicroOpDecodingDefault(DECODE_VECTOR, False)
  ds.addIllegalCheck(ctrl => ctrl(DECODE_VECTOR) && !lsu.host[VectorCsrService].vectorEnable)
  // Keep memory instructions illegal until an element sequencer is attached.
  if (port.isEmpty) ds.addIllegalCheck(ctrl => ctrl(DECODE_VECTOR))

  val capture = new layer.Execute(0) {
    port match {
      case Some(p) =>
        ELEMENT := p.cmd.payload
        assert(!(isValid && !isCancel && VECTOR) || p.cmd.valid, "vector LSU uop has no descriptor")
      case None => apply(ELEMENT).assignFromBits(B(0, apply(ELEMENT).getBitsWidth bits))
    }
    when(VECTOR) { bypass(SIZE) := apply(ELEMENT).size.resized } // truncated for words wider than LSLEN; the L1 uses size()
  }

  def size(e: CtrlLaneApi): UInt =
    e(VECTOR) ? e(ELEMENT).size | e(SIZE).resize(widthOf(e(ELEMENT).size))

  def access(e: CtrlLaneApi): Bool = !e(VECTOR) || e(ELEMENT).access

  def address(e: CtrlLaneApi, scalar: UInt): UInt = e(VECTOR) ? e(ELEMENT).address | scalar

  def msbFailed(e: CtrlLaneApi, scalar: UInt, extension: Bool): Bool =
    address(e, scalar).dropLow(Global.MIXED_WIDTH).asBools.map(_ =/= extension).orR

  // The low word of a split 8-byte element also needs bit 2 of its address clear
  def missAligned(e: CtrlLaneApi, scalar: Bool): Bool =
    if (lsu.vectorSplit) scalar || e(VECTOR) && e(ELEMENT).wide && e(ELEMENT).address(2) else scalar

  // The IO bus is 32 bits wide: an 8-byte element in an IO region takes an access fault on its low word
  def ioFault(e: CtrlLaneApi, fault: Bool): Unit =
    when(e(VECTOR) && e(ELEMENT).wide) { fault := True }

  // The low word of a split 8-byte element matches the triggers at both word addresses, so neither half accesses memory
  def triggerHits(e: CtrlLaneApi, bus: LsuTriggerBus): Bits = {
    val pp = lsu.host[PrivilegedPlugin]
    if (!lsu.vectorSplit || !pp.p.debugTriggersLsu || pp.p.debugTriggers == 0) bus.hits else new Area {
      val slots = pp.logic.harts(0).trigger.slots
      val upper = B(bus.virtual + 4)
      val raw = slots.map { s =>
        val m = s.tdata2.lsu.matcher
        val maskHit = (~((upper & m.mask) ^ (s.tdata2.value & m.mask))).andR
        val cmp = U(upper) < U(s.tdata2.value)
        val upperOk = s.tdata1.matcher.mux(0 -> maskHit, 1 -> maskHit, 2 -> !cmp, 3 -> cmp, default -> False)
        s.tdata2.enabled && s.tdata2.lsu.sizeOk && s.tdata2.lsu.virtualTrigger && (m.ok || upperOk)
      }
      val broken = slots.indices.scanLeft(False)((b, i) => slots(i).tdata1.chain && (b || !raw(i))).dropRight(1)
      val span = Cat(slots.indices.map(i => raw(i) && !broken(i) && !slots(i).tdata1.chain).reverse)
      val hits = (e(VECTOR) && e(ELEMENT).wide) ? span | bus.hits
    }.hits
  }

  // A beat enables its elements' bytes; a store-buffer retry uses the mask its store was pushed with
  def l1Mask(e: CtrlLaneApi, cmd: LsuL1Cmd, stored: Bits): Bits = {
    val mask = CombInit(AddressToMask(cmd.address, cmd.size, lsu.vectorWordWidth / 8))
    when(cmd.op === LsuL1CmdOpcode.LSU && e(VECTOR) && e(ELEMENT).beats.enable) { mask := e(ELEMENT).beats.mask }
    if (stored != null) when(cmd.op === LsuL1CmdOpcode.STORE_BUFFER) { mask := stored }
    mask
  }

  def storeData(e: CtrlLaneApi, data: Bits): Unit = {
    when(e(VECTOR)) { data := e(ELEMENT).storeData }
  }

  // noBeat: outside a TLB refill or hazard, the word is not cacheable or one of the LSU's exception or trigger causes is set
  def complete(e: CtrlLaneApi, trap: Bool, trapPort: Flow[Trap], data: Bits, storeBufferEmpty: Bool, raw: Bits, noBeat: Bool, checkFailure: Bool = null, checkHazard: Bool = null): Unit = {
    val element = e(ELEMENT)
    when(e.isValid && e(SEL) && e(VECTOR) && !element.last) { e.bypass(Global.COMMIT) := False }
    // Empty instructions finish without any cache, translation or IO access.
    when(e(VECTOR) && !element.access) { trap := False }
    // A beat never traps: an exception, a trigger hit or a non-cacheable word retries the rest element-wise
    val fallback = lsu.vectorBeat generate (e(VECTOR) && element.beats.enable && element.access && noBeat)
    if (lsu.vectorBeat) when(fallback) {
      trap := True
      trapPort.exception := False
      trapPort.code := TrapReason.REDO
    }
    if (lsu.vectorCheck) when(e(VECTOR) && element.check.enable && element.access) {
      trap := checkFailure || checkHazard
      trapPort.exception := False
      trapPort.code := TrapReason.REDO
    }
    port.foreach { p =>
      p.storeBufferEmpty := storeBufferEmpty
      p.rsp.valid := e.down.isFiring && e(SEL) && e(VECTOR)
      p.rsp.data := data
      if (lsu.vectorBeat) {
        p.rsp.raw := raw
        p.rsp.fallback := fallback
      }
      if (lsu.vectorCheck) {
        p.rsp.check.enable := element.check.enable
        p.rsp.check.slow := checkFailure && element.access
      }
      p.rsp.load := e(LOAD)
      p.rsp.access := element.access
      p.rsp.last := element.last
      p.rsp.uopId := e(Decode.UOP_ID)
      p.rsp.trap.valid := trap && element.access
      p.rsp.trap.payload.assignSomeByName(trapPort.payload)
    }
  }
}
