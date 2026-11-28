package vexiiriscv.execute.vector

import spinal.core._
import spinal.core.fiber.Retainer
import spinal.lib._
import vexiiriscv.Global
import vexiiriscv.decode.Decode
import vexiiriscv.misc.Trap
import vexiiriscv.riscv.Riscv._

// wordWidth is the L1 word: LSLEN, or wider when beats move wider words than scalar accesses
case class VectorLsuElement(split : Boolean = false, beat : Boolean = false, wordWidth : Int, withCheck : Boolean = false) extends Bundle {
  val address = UInt(XLEN bits)
  val size = UInt(log2Up(log2Up(wordWidth / 8 + 1)) bits)
  val storeData = Bits(wordWidth bits) // element in the low bytes, before LSU replication; a beat's whole word
  val access = Bool() // false for an empty instruction's finish micro-op
  val last = Bool()
  val check = withCheck generate new Bundle {
    val enable = Bool()
    val lastAddress = UInt(XLEN bits)
    val invalid = Bool()
  }
  val wide = split generate Bool() // low word of an 8-byte element: alignment and triggers cover all 8 bytes
  val beats = beat generate new Bundle {
    val enable = Bool() // an aligned wordWidth-bit access whose byte mask selects whole elements
    val mask = Bits(wordWidth / 8 bits)
  }
}

case class VectorLsuResult(beat : Boolean = false, wordWidth : Int, withCheck : Boolean = false, withEngine : Boolean = false) extends Bundle {
  val data = Bits(LSLEN bits) // element in the low bytes, without sign extension
  val raw = beat generate Bits(wordWidth bits) // the aligned memory word of a beat
  val check = withCheck generate new Bundle {
    val enable, slow = Bool()
    val physical, lastPhysical = withEngine generate Global.PHYSICAL_ADDRESS() // translations of the first and last byte
    val refill = withEngine generate Bool() // the failure is a TLB miss of either end
  }
  val fallback = beat generate Bool() // a beat that could not complete as one: the rest goes element-wise
  val load = Bool()
  val access, last = Bool()
  val uopId = Decode.UOP_ID()
  val trap = Flow(Trap(0, false))
}

// Commands accompany the lane's address-stage uop; results fire at the LSU control stage, including traps.
case class VectorLsuPort(split : Boolean = false, beat : Boolean = false, wordWidth : Int, withCheck : Boolean = false, withEngine : Boolean = false) extends Bundle {
  val cmd = Flow(VectorLsuElement(split, beat, wordWidth, withCheck))
  val rsp = Flow(VectorLsuResult(beat, wordWidth, withCheck, withEngine))
  val storeBufferEmpty = Bool()
}

object VectorEngineAccess {
  val tagWidth = 3 // replay slot and retry epoch
}

// One aligned L1 word of a committed transfer, physically addressed; the tag returns with its result
case class VectorEngineCmd(wordWidth : Int) extends Bundle {
  val address = Global.PHYSICAL_ADDRESS()
  val store = Bool()
  val mask = Bits(wordWidth / 8 bits)
  val data = Bits(wordWidth bits)
  val tag = UInt(VectorEngineAccess.tagWidth bits)
}

// Result of every engine access at the LSU control stage
case class VectorEngineRsp(wordWidth : Int) extends Bundle {
  val tag = UInt(VectorEngineAccess.tagWidth bits)
  val ok = Bool() // a load read its word, a store wrote it
  val storeBufferHit = Bool() // the line is in the store buffer; retried once the buffer drained
  val error = Bool() // bus error of a cached line
  val data = Bits(wordWidth bits)
}

case class VectorEnginePort(wordWidth : Int, storeBufferPtrWidth : Int, xlen : Int, pcWidth : Int) extends Bundle {
  val cmd = Stream(VectorEngineCmd(wordWidth))
  val rsp = Flow(VectorEngineRsp(wordWidth))
  val accept = Bool() // from the engine: rsp.tag is the access it expects; other results have no side effect
  val starving = Bool() // from the engine: it waited too long for a slot, competing requests hold
  val virtual = UInt(xlen bits) // from the engine: virtual address and PC of the access rsp.tag names
  val pc = UInt(pcWidth bits)
  val storeBuffer = new Bundle {
    val push, free, empty = Bool()
    val occupancy = UInt(storeBufferPtrWidth bits)
  }
  val scalar = new Bundle {
    val address = Global.PHYSICAL_ADDRESS() // from the LSU: the scalar access at the control stage
    val hit = Bool() // from the engine: it touches a line of a pending transfer
    val retry = Bool() // from the LSU: that access retries
  }
}

trait VectorLsuService {
  val vectorLsuLock = Retainer()
  var vectorLsuPort = Option.empty[VectorLsuPort]
  def withVector: Boolean
  def vectorElen: Int
  def vectorCheck: Boolean = false
  def vectorEngine: Boolean = false // checked unit-stride transfers run after commit on their own LSU requester
  var vectorEnginePort = Option.empty[VectorEnginePort]
  def vectorStoreBufferPtrWidth: Int = 1
  def vectorBeat: Boolean // unit-stride forms move whole L1 words
  def vectorWordWidth: Int = LSLEN.get // L1 word width; beats move words of this size
  // EEW-64 elements take two 32-bit micro-ops, low word first, when the LSU is 32 bits wide
  def vectorSplit: Boolean = withVector && vectorElen == 64 && LSLEN.get < 64
  def newVectorLsuPort(): VectorLsuPort = {
    require(withVector, "vector LSU support is disabled")
    require(vectorLsuPort.isEmpty, "only one vector LSU sequencer is supported")
    val port = VectorLsuPort(vectorSplit, vectorBeat, vectorWordWidth, vectorCheck, vectorEngine)
    vectorLsuPort = Some(port)
    port
  }
  def newVectorEnginePort(): VectorEnginePort = {
    require(vectorEngine && vectorEnginePort.isEmpty)
    val port = VectorEnginePort(vectorWordWidth, vectorStoreBufferPtrWidth, XLEN.get, Global.PC_WIDTH.get)
    vectorEnginePort = Some(port)
    port
  }
}
