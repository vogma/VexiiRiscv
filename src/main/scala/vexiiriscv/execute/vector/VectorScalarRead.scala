package vexiiriscv.execute.vector

import spinal.core._
import spinal.lib._

object VectorScalarReadOp {
  val CPOP = 0
  val FIRST = 1
  val MOVE = 2
}

case class VectorScalarReadCmd(p: VectorRegFileParam) extends Bundle {
  val op = UInt(2 bits)
  val vs2 = UInt(5 bits)
  val vl = UInt(log2Up(p.vlen) + 1 bits)
  val sew = UInt(2 bits)
  val unmasked = Bool()
}

/**
 * vcpop.m, vfirst.m and vmv.x.s on a VRF read port of their own: one word read per cycle, the masked body bits
 * registered, then counted. done pulses with the result; result holds it until the next command.
 */
class VectorScalarRead(p: VectorRegFileParam, xlen: Int, elen: Int) extends Component {
  val io = new Bundle {
    val cmd = slave(Flow(VectorScalarReadCmd(p)))
    val read = master(VrfReadPort(p))
    val v0 = in Bits(p.vlen bits)
    val busy, done = out Bool()
    val result = out Bits(xlen bits)
  }
  val indexWidth = log2Up(p.vlen) + 1
  val command = Reg(VectorScalarReadCmd(p))
  val running = RegInit(False)
  val index = Reg(UInt(indexWidth bits)) // mask bit of the next word read
  def word(reg: UInt, bit: UInt): UInt =
    ((reg.resize(p.addressWidth) << p.beatWidth) + (bit >> log2Up(p.dlen)).resize(p.addressWidth)).resize(p.addressWidth)

  // The first word is read in the command cycle; vmv.x.s and bodies within one word need no more
  val issue = new Area {
    val op = io.cmd.valid ? io.cmd.op | command.op
    val vl = io.cmd.valid ? io.cmd.vl | command.vl
    val bit = io.cmd.valid ? U(0, indexWidth bits) | index
    val valid = io.cmd.valid || running
    val last = op === VectorScalarReadOp.MOVE || bit + p.dlen >= vl
    io.read.cmd.valid := valid
    io.read.cmd.payload := word(io.cmd.valid ? io.cmd.vs2 | command.vs2, bit)
    when(io.cmd.valid) { command := io.cmd.payload }
    when(valid) {
      index := bit + p.dlen
      running := !last
    }
  }

  val x1 = new Area {
    val valid = RegNext(issue.valid) init(False)
    val last = RegNext(issue.valid && issue.last) init(False)
    val base = RegNext(issue.bit)
    val ones = B(p.dlen bits, default -> True)
    val remaining = command.vl - base
    val body = (remaining >= p.dlen) ? ones | ~(ones |<< remaining(log2Up(p.dlen) - 1 downto 0))
    val enabled = command.unmasked ? ones | io.v0.subdivideIn(p.dlen bits)((base >> log2Up(p.dlen)).resized)
    val maskWord = io.read.rsp & body & enabled
    val element = io.read.rsp(elen - 1 downto 0)
  }

  val x2 = new Area {
    val valid = RegNext(x1.valid) init(False)
    val last = RegNext(x1.last) init(False)
    val base = RegNext(x1.base)
    val bits = RegNext(x1.maskWord)
    val element = RegNext(x1.element)
    val count = Reg(UInt(indexWidth bits))
    val found = Reg(Bool())
    val first = Reg(UInt(indexWidth bits))
    when(io.cmd.valid) {
      count := 0
      found := False
    }
    val total = count + CountOne(bits).resize(indexWidth)
    val hit = bits.orR
    val position = base + OHToUInt(OHMasking.first(bits)).resize(indexWidth)
    when(valid) {
      count := total
      when(hit && !found) {
        found := True
        first := position
      }
    }
    // A 64-bit element gives its low XLEN bits (norm:vmv-x-s_op); no set bit gives vfirst -1
    val moved = command.sew.mux(
      U(0) -> element(7 downto 0).asSInt.resize(xlen).asBits,
      U(1) -> element(15 downto 0).asSInt.resize(xlen).asBits,
      U(2) -> element(31 downto 0).asSInt.resize(xlen).asBits,
      default -> (if (elen == 64) element(xlen - 1 downto 0) else element(31 downto 0).asSInt.resize(xlen).asBits))
    val firstIndex = found ? first | position
    val firstValue = (found || hit) ? firstIndex.resize(xlen).asBits | B(xlen bits, default -> True)
    val value = command.op.mux(
      U(VectorScalarReadOp.CPOP) -> total.resize(xlen).asBits,
      U(VectorScalarReadOp.FIRST) -> firstValue,
      default -> moved)
    val result = Reg(Bits(xlen bits))
    when(valid && last) { result := value }
    io.done := valid && last
    io.result := io.done ? value | result
  }

  io.busy := running || x1.valid || x2.valid
  assert(!(io.cmd.valid && io.busy), "scalar read command while busy")
}
