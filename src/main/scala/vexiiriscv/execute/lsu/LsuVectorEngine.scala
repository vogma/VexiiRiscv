package vexiiriscv.execute.lsu

import spinal.core._
import spinal.lib._
import spinal.lib.misc.pipeline._
import vexiiriscv.execute.vector.{VectorEngineAccess, VectorEnginePort}

import scala.collection.mutable.ArrayBuffer

// Committed vector transfers through the shared L1: aligned, physically addressed words
class LsuVectorEngine(val io : VectorEnginePort, cachedBits : Int) extends Area {
  val FROM_ENGINE = Payload(Bool())
  val TAG = Payload(UInt(VectorEngineAccess.tagWidth bits))
  val DATA = Payload(Bits(cachedBits bits))
  val wordLow = log2Up(cachedBits / 8)

  // The arbiter's lowest priority port, held while an earlier access waits for its refill or the store-buffer drain
  def request(ports : ArrayBuffer[Stream[LsuL1Cmd]], refillWait : Bool, storeBufferEmpty : Bool, withStoreBuffer : Boolean) = new Area {
    val sbWaiter = if (withStoreBuffer) RegInit(False) clearWhen(storeBufferEmpty) else False
    val held = refillWait || sbWaiter
    val cmd = io.cmd.haltWhen(held)
    val port = ports.addRet(Stream(LsuL1Cmd()))
    port.arbitrationFrom(cmd)
    port.address := cmd.address.resized
    port.size := wordLow
    port.load := !cmd.store
    port.store := cmd.store
    port.execute := False
    port.atomic := False
    port.clean := False
    port.invalidate := False
    port.guest := False
    port.op := LsuL1CmdOpcode.ACCESS
    port.storeId := 0
    val index = ports.size - 1
  }

  // A store of the reserved word that writes the reserved byte
  def hitsReservation(reserved : UInt, physical : UInt, mask : Bits) : Bool = {
    val high = widthOf(reserved) - 1
    reserved(high downto wordLow) === physical(high downto wordLow) && mask(reserved(wordLow - 1 downto 0))
  }
}
