package vexiiriscv.execute.vector

import spinal.core._
import spinal.lib._

// The inclusive endpoints cover inactive elements too; an empty or wrapping range takes the element path.
class VectorMemoryRange(xlen : Int, vlen : Int, vlWidth : Int, startWidth : Int) extends Component {
  require(vlen <= 4096)
  val io = new Bundle {
    val uop = in Bits(32 bits)
    val base = in UInt(xlen bits)
    val vl = in UInt(vlWidth bits)
    val vstart = in UInt(startWidth bits)
    val lo, last = out UInt(xlen bits)
    val invalid = out Bool()
  }
  val whole = io.uop(24 downto 20) === 8
  val mask = io.uop(24 downto 20) === 11
  val size = io.uop(14 downto 12).mux(B"000" -> U(0, 2 bits), B"101" -> U(1, 2 bits), B"110" -> U(2, 2 bits), default -> U(3, 2 bits))
  val evl = UInt((vlWidth + 1) bits)
  evl := io.vl.resized
  when(mask) { evl := ((io.vl.resize(vlWidth + 1) + 7) >> 3).resized }
  when(whole) { evl := (((io.uop(31 downto 29).asUInt.resize(vlWidth + 1) + 1) << log2Up(vlen / 8)) >> size).resized }
  val end = io.base.resize(xlen + 1) + (evl.resize(xlen + 1) << size).resize(xlen + 1)
  val begin = io.base.resize(xlen + 1) + (io.vstart.resize(xlen + 1) << size).resize(xlen + 1)
  io.lo := begin.resized
  io.last := (end - 1).resized
  val alignment = ((U(1, 4 bits) << size) - 1).resize(3)
  io.invalid := io.vstart >= evl || end.msb || begin.msb || (io.base(2 downto 0) & alignment) =/= 0
}
