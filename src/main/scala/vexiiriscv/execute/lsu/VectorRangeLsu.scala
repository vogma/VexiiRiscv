package vexiiriscv.execute.lsu

import spinal.core._
import spinal.lib._
import spinal.lib.misc.pipeline._
import vexiiriscv.Global
import vexiiriscv.memory._

// The last byte uses the same TLB storage and permission request as the first byte.
class VectorRangeLsu(lsu : LsuPlugin, vector : VectorLsuHooks, ats : AddressTranslationService,
                     storage : Any, request : AddressTranslationReq) extends Area {
  import lsu.timingParameter._
  val layer = lsu.layer
  val elp = layer.lane
  val address = new layer.Execute(addressAt) {
    val LAST = insert(apply(vector.ELEMENT).check.lastAddress.resize(Global.MIXED_WIDTH))
  }
  val port = ats.newTranslationPort(
    nodes = Seq(elp.execute(addressAt).down, elp.execute(addressAt + 1).down),
    req = request.copy(PRE_ADDRESS = address.LAST),
    usage = AddressTranslationPortUsage.LOAD_STORE,
    portSpec = lsu.translationPortParameter, storageSpec = storage)
  val pma = new layer.Execute(pmaAt) {
    val port = new PmaPort(Global.PHYSICAL_WIDTH, List(LsuL1.LINE_BYTES), List(PmaLoad, PmaStore, PmaLoadExecute))
    port.cmd.address := apply(VectorRangeLsu.this.port.keys.TRANSLATED)
    port.cmd.op(0) := apply(LsuL1.STORE)
    port.cmd.op(1) := False
    val RSP = insert(port.rsp)
  }
  def result(e : CtrlLaneApi, firstPort : AddressTranslationRsp, cached : Payload[PmaRsp]) = new Area {
    val first = firstPort.keys
    val last = port.keys
    val element = e(vector.ELEMENT)
    def msb(address : UInt, extension : Bool) = address.dropLow(Global.MIXED_WIDTH).asBools.map(_ =/= extension).orR
    val failure = element.check.invalid || msb(element.address, e(first.ADDRESS_EXTENSION)) ||
      msb(element.check.lastAddress, e(last.ADDRESS_EXTENSION)) ||
      e(first.PAGE_FAULT) || e(first.ACCESS_FAULT) || e(first.REFILL) ||
      e(last.PAGE_FAULT) || e(last.ACCESS_FAULT) || e(last.REFILL) ||
      e(cached).fault || e(pma.RSP).fault
    val hazard = e(first.HAZARD) || e(last.HAZARD)
    val refill = e(first.REFILL) || e(last.REFILL)
  }
}
