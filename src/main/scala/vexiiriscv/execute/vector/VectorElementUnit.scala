package vexiiriscv.execute.vector

import spinal.core._
import spinal.lib._
import vexiiriscv.misc.DivRadix

object VectorElementOp {
  val MUL = 0   // low SEW bits of vs2 * vs1
  val MULH = 1  // high SEW bits of vs2 * vs1
  val WMUL = 2  // 2*SEW-bit vs2 * vs1
  val MACC = 3  // vd +/- vs1 * vs2, low SEW bits
  val MADD = 4  // vs2 +/- vs1 * vd, low SEW bits
  val WMACC = 5 // 2*SEW-bit vd + vs1 * vs2
  val SMUL = 6  // vs2 * vs1 >> (SEW - 1), rounded by vxrm and saturated
  val DIV = 7   // quotient, signed when command.signed
  val REM = 8   // remainder, signed when command.signed
  val CPOP = 9
  val FIRST = 10
  val IOTA = 11
  val SLIDEUP = 12
  val SLIDEDOWN = 13
  val SLIDE1UP = 14
  val SLIDE1DOWN = 15
  val GATHER = 16
  val GATHEREI16 = 17
  val COMPRESS = 18
  def width = 5
}

case class VectorElementCmd(p: VectorRegFileParam, xlen: Int) extends Bundle {
  val vd, vs1, vs2 = UInt(5 bits)
  val vl = UInt(log2Up(p.vlen) + 1 bits)
  val vlmax = UInt(log2Up(p.vlen) + 1 bits)
  val sew = UInt(2 bits)
  val op = UInt(VectorElementOp.width bits)
  val scalar = Bits(xlen bits)
  val scalarOperand, unmasked = Bool()
  val signed = Bool()    // vs2, or vd as the MADD multiplicand
  val signedVs1 = Bool() // vs1 or the scalar
  val negate = Bool()    // MACC and MADD subtract the product
  val vxrm = Bits(2 bits)
}

// One element per cycle from element 0: read in cycle t, extract and extend in t+1, multiply in t+2 and t+3,
// finish in t+4 and write in t+5. Division serializes active elements; inactive elements take a cycle and no reads.
// With ELEN 64 an active SEW-64 multiply takes three passes of the 33 x 33 multiplier, reading its element in each,
// and the divider, iota counts, gather indices and permuted data are 64 bits wide.
// vcpop and vfirst take one DLEN-bit mask word per cycle: read in t, mask in t+1, count and find in t+2.
// beatGather runs vrgather.vv (and vrgatherei16.vv at SEW 16) a destination word at a time: it reads the index word,
// then only the source words its active in-range indices select, and writes the word once.
class VectorElementUnit(val p: VectorRegFileParam, val xlen: Int, val elen: Int = 32, val slides: Boolean = false,
                        val beatCompress: Boolean = false, val beatMul: Boolean = false, val beatGather: Boolean = false) extends Component {
  require((p.dlen == 64 || p.dlen == 128) && p.readPorts >= 3)
  require(xlen == 32 || xlen == 64)
  require(elen == 32 || elen == 64)
  // A result element replicated over the VRF word; the write mask selects its bytes
  def fill(v: Bits, bits: Int): Bits = {
    val e = if (v.getWidth == bits) v else v(bits - 1 downto 0)
    if (bits == p.dlen) e else e #* (p.dlen / bits)
  }
  val io = new Bundle {
    val cmd = slave(Flow(VectorElementCmd(p, xlen)))
    val reads = Vec.fill(3)(master(VrfReadPort(p)))
    val write = master(Flow(VrfWriteCmd(p)))
    val v0 = in Bits(p.vlen bits)
    val busy, done = out Bool()
    val result = out Bits(xlen bits)
    val saturated = out Bool() // an active element saturated; holds from done until the next command
  }

  val command = Reg(VectorElementCmd(p, xlen))
  def is(op: Int): Bool = command.op === op
  val widen = is(VectorElementOp.WMUL) || is(VectorElementOp.WMACC)
  val divide = is(VectorElementOp.DIV) || is(VectorElementOp.REM)
  val wordScan = is(VectorElementOp.CPOP) || is(VectorElementOp.FIRST)
  val scan = wordScan || is(VectorElementOp.IOTA)
  val permute = command.op >= VectorElementOp.SLIDEUP
  val count = Reg(UInt(log2Up(p.vlen) + 1 bits)) init(0)
  val result = Reg(Bits(xlen bits))
  io.result := result
  val divPending = RegInit(False)
  val madd = is(VectorElementOp.MADD)
  val readVd = is(VectorElementOp.MACC) || madd || is(VectorElementOp.WMACC)
  val running = RegInit(False)
  val busy = RegInit(False)
  val saturated = RegInit(False)
  val index = Reg(UInt(log2Up(p.vlen) bits)) init(0)
  io.busy := busy
  io.saturated := saturated

  // Word of a register group holding its byte offset
  val offsetWidth = log2Up(p.vlen) + 1
  def word(reg: UInt, offset: UInt): UInt =
    ((reg.resize(p.addressWidth) << p.beatWidth) + (offset >> log2Up(p.beatBytes)).resize(p.addressWidth)).resize(p.addressWidth)

  when(io.cmd.valid) {
    command := io.cmd.payload
    running := True
    busy := True
    saturated := False
    index := 0
    count := 0
    result := (io.cmd.op === VectorElementOp.FIRST) ? B(xlen bits, default -> True) | B(0, xlen bits)
  }

  // SEW-64 multiply passes: lo*lo, lo(x)*hi(y), hi(x)*lo(y); the low 64 product bits do not depend on the signs
  val split = elen == 64 generate (command.sew === 3 && command.op <= VectorElementOp.SMUL)
  val pass = elen == 64 generate (Reg(UInt(2 bits)) init(0))
  if (elen == 64) when(io.cmd.valid) { pass := 0 }

  val issue = new Area {
    val advance = running && !divPending && !permute
    val active = advance && command.vl =/= 0 && (wordScan || command.unmasked || io.v0(index))
    // An element moves on after its third pass, or at once if inactive
    val step = if (elen == 64) advance && (!split || !active || pass === 2) else advance
    val stride = wordScan ? U(p.dlen, offsetWidth bits) | U(1, offsetWidth bits)
    val last = step && (command.vl === 0 || index.resize(offsetWidth) + stride >= command.vl)
    val offset = (index.resize(offsetWidth) << command.sew).resize(offsetWidth)
    val vdOffset = widen ? (offset << 1).resize(offsetWidth) | offset

    io.reads(0).cmd.valid := active
    io.reads(0).cmd.payload := word(command.vs2, scan ? (index.resize(offsetWidth) >> 3) | offset)
    io.reads(1).cmd.valid := active && !command.scalarOperand && !scan
    io.reads(1).cmd.payload := word(command.vs1, offset)
    io.reads(2).cmd.valid := active && readVd
    io.reads(2).cmd.payload := word(command.vd, vdOffset)

    when(active && divide) { divPending := True }
    if (elen == 64) when(advance) { pass := step ? U(0, 2 bits) | pass + 1 }
    when(step) {
      index := (index.resize(offsetWidth) + stride).resized
      when(last) { running := False }
    }
  }

  // Element extraction from the read words, extended to ELEN + 1 bits
  val x1 = new Area {
    val valid = RegNext(issue.active) init(False)
    val last = RegNext(issue.last) init(False)
    val pass = elen == 64 generate RegNext(VectorElementUnit.this.pass)
    val maskBit = RegNext(index.resize(log2Up(p.dlen)))
    val elementIndex = RegNext(index)
    val byte = RegNext(issue.offset.resize(log2Up(p.beatBytes)))
    val vdByte = RegNext(issue.vdOffset.resize(log2Up(p.beatBytes)))
    val address = RegNext(word(command.vd, issue.vdOffset))

    def extend(v: Bits, size: UInt, signed: Bool): SInt = if (elen == 64) {
      def from(w: Int) = signed ? v(w - 1 downto 0).asSInt.resize(65) | v(w - 1 downto 0).asUInt.resize(65).asSInt
      size.mux(U(0) -> from(8), U(1) -> from(16), U(2) -> from(32), default -> from(64))
    } else size.mux(
      U(0) -> (signed ? v(7 downto 0).asSInt.resize(33) | v(7 downto 0).asUInt.resize(33).asSInt),
      U(1) -> (signed ? v(15 downto 0).asSInt.resize(33) | v(15 downto 0).asUInt.resize(33).asSInt),
      default -> (signed ? v(31 downto 0).asSInt.resize(33) | v(31 downto 0).asUInt.resize(33).asSInt)
    )
    def element(data: Bits, at: UInt): Bits = (data >> (at << 3)).resize(elen)
    val a = element(io.reads(0).rsp, byte)
    // A scalar wider than XLEN is sign-extended (norm:vop-vx_rs1_sext_sewbits)
    val scalar = elen == 64 generate command.scalar.asSInt.resize(64).asBits
    val b = command.scalarOperand ? (if (elen == 64) scalar else command.scalar.resize(32)) | element(io.reads(1).rsp, byte)
    val c = element(io.reads(2).rsp, vdByte)
    // vmadd/vnmsub multiply vd and add vs2; the others multiply vs2 and add vd
    val x = extend(madd ? c | a, command.sew, command.signed)
    val y = extend(b, command.sew, command.signedVs1)
    val addend = madd ? a | c
    val intMin = command.sew.mux(U(0) -> S(-128, elen + 1 bits), U(1) -> S(-32768, elen + 1 bits), default -> S(BigInt(-1) << 31, elen + 1 bits))
    // Multiplier operands: the extended elements, or zero-extended 32-bit halves of a SEW-64 pass
    def lo(v: SInt): SInt = (False ## v(31 downto 0)).asSInt
    def hi(v: SInt): SInt = (False ## v(63 downto 32)).asSInt
    val mulX = if (elen == 64) split ? ((pass === 2) ? hi(x) | lo(x)) | x(32 downto 0) else x
    val mulY = if (elen == 64) split ? ((pass === 1) ? hi(y) | lo(y)) | y(32 downto 0) else y
    val hit = io.reads(0).rsp(maskBit)
    when(valid && is(VectorElementOp.IOTA)) { count := count + hit.asUInt }
    // Mask word from element elementIndex: body bits below vl, active under v0
    val remaining = command.vl - elementIndex.resize(offsetWidth)
    val ones = B(p.dlen bits, default -> True)
    val body = (remaining >= p.dlen) ? ones | ~(ones |<< remaining(log2Up(p.dlen) - 1 downto 0))
    val enabled = command.unmasked ? ones | io.v0.subdivideIn(p.dlen bits)((elementIndex >> log2Up(p.dlen)).resized)
    val maskWord = io.reads(0).rsp & body & enabled
    val overflow = x === intMin && y === intMin // the only vsmul product that does not fit (norm:vsmul_op)
  }

  val wordCount = new Area {
    val valid = RegNext(x1.valid && wordScan) init(False)
    val bits = RegNext(x1.maskWord)
    val base = RegNext(x1.elementIndex)
    val total = count + CountOne(bits).resize(count.getWidth)
    when(valid) {
      count := total
      when(is(VectorElementOp.CPOP)) { result := total.resize(xlen).asBits }
      when(is(VectorElementOp.FIRST) && bits.orR && result.msb) {
        result := (base + OHToUInt(OHMasking.first(bits)).resize(base.getWidth)).resize(xlen).asBits
      }
    }
  }

  // Unsigned division of magnitudes, then restore the quotient or remainder sign
  val division = new Area {
    val core = new DivRadix(elen, 2)
    core.io.flush := False
    core.io.cmd.valid := x1.valid && divide
    core.io.cmd.normalized := False
    core.io.cmd.iterations := 0
    core.io.cmd.a := (x1.x.msb ? -x1.x | x1.x).asUInt.resized
    core.io.cmd.b := (x1.y.msb ? -x1.y | x1.y).asUInt.resized
    core.io.rsp.ready := True
    val address = RegNextWhen(x1.address, core.io.cmd.fire)
    val vdByte = RegNextWhen(x1.vdByte, core.io.cmd.fire)
    val last = RegNextWhen(x1.last, core.io.cmd.fire) init(False)
    val revert = RegNextWhen(is(VectorElementOp.REM) ? x1.x.msb |
      ((x1.x.msb ^ x1.y.msb) && x1.y =/= 0), core.io.cmd.fire)
    val magnitude = is(VectorElementOp.REM) ? core.io.rsp.remain | core.io.rsp.result
    val result = (revert ? (~magnitude + 1) | magnitude).asBits
    when(core.io.rsp.fire) { divPending := False }
    assert(!(core.io.cmd.valid && !core.io.cmd.ready), "vector divide issued while busy")
  }

  // 33 x 33 signed multiplier with two pipeline registers
  val operands = !beatMul generate new Area {
    val valid = RegNext(x1.valid && !divide && !scan) init(False)
    val last = RegNext(x1.last && !divide && !scan) init(False)
    val vdByte = RegNext(x1.vdByte)
    val address = RegNext(x1.address)
    val x = RegNext(x1.mulX)
    val y = RegNext(x1.mulY)
    val addend = RegNext(x1.addend)
    val overflow = RegNext(x1.overflow)
    val pass = elen == 64 generate RegNext(x1.pass)
  }
  val m1 = !beatMul generate new Area {
    val valid = RegNext(operands.valid) init(False)
    val last = RegNext(operands.last) init(False)
    val vdByte = RegNext(operands.vdByte)
    val address = RegNext(operands.address)
    val product = RegNext(operands.x * operands.y)
    val addend = RegNext(operands.addend)
    val overflow = RegNext(operands.overflow)
    val pass = elen == 64 generate RegNext(operands.pass)
  }
  val m2 = new Area {
    val valid = if (beatMul) False else RegNext(m1.valid) init(False)
    val last = if (beatMul) False else RegNext(m1.last) init(False)
    val vdByte = if (beatMul) U(0, log2Up(p.beatBytes) bits) else RegNext(m1.vdByte)
    val address = if (beatMul) U(0, p.addressWidth bits) else RegNext(m1.address)
    val product = if (beatMul) S(0, 66 bits) else RegNext(m1.product)
    val addend = if (beatMul) B(0, elen bits) else RegNext(m1.addend)
    val overflow = if (beatMul) False else RegNext(m1.overflow)
    val pass = elen == 64 generate (if (beatMul) U(0, 2 bits) else RegNext(m1.pass))
  }

  // Half selection, accumulation, vsmul rounding (norm:vxrm_op) and saturation (norm:vxsat_op_vsmul)
  val finish = new Area {
    val product = m2.product.asBits
    // ELEN 64: pass 0 or a single pass adds the 64-bit product to the addend, passes 1 and 2 their low word at bit 32
    val first = elen == 64 generate (m2.pass === 0)
    val low = if (elen == 64) first ? product(63 downto 0) | (product(31 downto 0) ## B(0, 32 bits)) else product(31 downto 0)
    val term = command.negate ? (~low.asUInt + 1) | low.asUInt
    val accumulate = elen == 64 generate (is(VectorElementOp.MACC) || madd || is(VectorElementOp.WMACC))
    val partial = elen == 64 generate Reg(UInt(64 bits))
    val base = elen == 64 generate (first ? (accumulate ? m2.addend.asUInt | U(0, 64 bits)) | partial)
    val sum = ((if (elen == 64) base else m2.addend.asUInt) + term).asBits
    if (elen == 64) when(m2.valid) { partial := sum.asUInt }
    val high = command.sew.mux(
      U(0) -> product(15 downto 8).resize(32),
      U(1) -> product(31 downto 16).resize(32),
      default -> product(63 downto 32)
    )
    val shifted = command.sew.mux(U(0) -> product(38 downto 7), U(1) -> product(46 downto 15), default -> product(62 downto 31))
    val lsb = command.sew.mux(U(0) -> product(7), U(1) -> product(15), default -> product(31))
    val half = command.sew.mux(U(0) -> product(6), U(1) -> product(14), default -> product(30))
    val sticky = command.sew.mux(U(0) -> product(5 downto 0).orR, U(1) -> product(13 downto 0).orR, default -> product(29 downto 0).orR)
    val rounded = (shifted.asUInt + VectorFixedPoint.roundIncrement(lsb, half, sticky, command.vxrm).asUInt).asBits
    val intMax = command.sew.mux(U(0) -> B(0x7f, 32 bits), U(1) -> B(0x7fff, 32 bits), default -> B(0x7fffffff, 32 bits))
    val fractional = m2.overflow ? intMax | rounded
    val multiplyResult = if (elen == 64) command.op.mux(
      U(VectorElementOp.MULH) -> high.resize(64),
      U(VectorElementOp.SMUL) -> fractional.resize(64),
      default -> sum
    ) else command.op.mux(
      U(VectorElementOp.MULH) -> high,
      U(VectorElementOp.MACC) -> sum,
      U(VectorElementOp.MADD) -> sum,
      U(VectorElementOp.WMACC) -> sum,
      U(VectorElementOp.SMUL) -> fractional,
      default -> low
    )
    when(m2.valid && is(VectorElementOp.SMUL) && m2.overflow) { saturated := True }

    val result = divide ? division.result.resize(elen) | multiplyResult
    val vdByte = divide ? division.vdByte | m2.vdByte
    val eew = widen ? (command.sew + 1) | command.sew
    val data = if (elen == 64) eew.mux(U(0) -> fill(result, 8), U(1) -> fill(result, 16),
      U(2) -> fill(result, 32), default -> fill(result, 64)) else
      eew.mux(U(0) -> fill(result, 8), U(1) -> fill(result, 16), default -> fill(result, 32))
    val bytes = if (elen == 64) eew.mux(U(0) -> B"x01", U(1) -> B"x03", U(2) -> B"x0F", default -> B"xFF") else
      eew.mux(U(0) -> B"0001", U(1) -> B"0011", default -> B"1111")
    val mask = (bytes.resize(p.beatBytes) << vdByte).resize(p.beatBytes)
    // A SEW-64 multiply writes after its third pass
    val write = if (elen == 64) m2.valid && (!split || m2.pass === 2) else m2.valid
  }

  val writeback = new Area {
    val valid = RegNext(finish.write || division.core.io.rsp.fire || (scan && is(VectorElementOp.IOTA) && x1.valid)) init(False)
    val last = RegNext((scan && x1.last) || m2.last || (divide && ((division.core.io.rsp.fire && division.last) || (x1.last && !x1.valid)))) init(False)
    val address = RegNext(scan ? x1.address | (divide ? division.address | m2.address))
    val scanData = if (elen == 64) command.sew.mux(U(0) -> fill(count.resize(8).asBits, 8), U(1) -> fill(count.resize(16).asBits, 16),
      U(2) -> fill(count.resize(32).asBits, 32), default -> fill(count.resize(64).asBits, 64)) else command.sew.mux(U(0) -> fill(count.resize(8).asBits, 8),
      U(1) -> fill(count.resize(16).asBits, 16), default -> fill(count.resize(32).asBits, 32))
    val scanBytes = if (elen == 64) command.sew.mux(U(0) -> B"x01", U(1) -> B"x03", U(2) -> B"x0F", default -> B"xFF") else
      command.sew.mux(U(0) -> B"0001", U(1) -> B"0011", default -> B"1111")
    val scanMask = (scanBytes.resize(p.beatBytes) << x1.vdByte).resize(p.beatBytes)
    val data = RegNext(scan ? scanData | finish.data)
    val mask = RegNext(scan ? scanMask | finish.mask)
    io.write.valid := valid
    io.write.address := address
    io.write.data := data
    io.write.mask := mask
  }

  // Gather indices are read first; the following cycle reads the selected data word.
  val permutation = new Area {
    val gather = is(VectorElementOp.GATHER) || is(VectorElementOp.GATHEREI16)
    // With beat compress, vcompress runs in the beat unit
    val compress = if (beatCompress) False else is(VectorElementOp.COMPRESS)
    val vectorIndex = gather && !command.scalarOperand
    val indexSew = is(VectorElementOp.GATHEREI16) ? U(1, 2 bits) | command.sew
    val wordwise = if (beatGather) vectorIndex && (is(VectorElementOp.GATHER) || command.sew === 1) else False
    val advance = running && permute && !wordwise
    val active = advance && command.vl =/= 0 && (compress || command.unmasked || io.v0(index))
    val last = advance && (command.vl === 0 || index.resize(offsetWidth) + 1 >= command.vl)
    val indexOffset = (index.resize(offsetWidth) << indexSew).resize(offsetWidth)
    val maskOffset = index.resize(offsetWidth) >> 3
    when(permute) {
      io.reads(0).cmd.valid := active && (vectorIndex || compress)
      io.reads(0).cmd.payload := word(command.vs1, compress ? maskOffset | indexOffset)
      io.reads(1).cmd.valid := False
      io.reads(2).cmd.valid := False
    }
    when(advance) {
      index := index + 1
      when(last) { running := False }
    }

    val valid1 = RegNext(active) init(False)
    val last1 = RegNext(last) init(False)
    val index1 = RegNext(index)
    val byte1 = RegNext(indexOffset.resize(log2Up(p.beatBytes)))
    // Indices and offsets are unsigned; a 64-bit index is compared in full, also on RV32
    val indexWidth = scala.math.max(xlen, elen)
    val rawIndex = (io.reads(0).rsp >> (byte1 << 3)).resize(elen)
    val selectedIndex = if (elen == 64) indexSew.mux(U(0) -> rawIndex(7 downto 0).asUInt.resize(indexWidth),
      U(1) -> rawIndex(15 downto 0).asUInt.resize(indexWidth), U(2) -> rawIndex(31 downto 0).asUInt.resize(indexWidth),
      default -> rawIndex.asUInt.resize(indexWidth)) else indexSew.mux(U(0) -> rawIndex(7 downto 0).asUInt.resize(xlen),
      U(1) -> rawIndex(15 downto 0).asUInt.resize(xlen), default -> rawIndex.asUInt.resize(xlen))
    // With beat slides only vector-index gathers and compress remain here
    val offset = (if (slides) selectedIndex.resize(indexWidth) else vectorIndex ? selectedIndex | command.scalar.asUInt.resize(indexWidth)).resize(indexWidth + 1)
    val source = UInt(indexWidth + 1 bits)
    val keep = Bool()
    val scalar = Bool()
    source := index1.resize(indexWidth + 1)
    keep := True
    scalar := False
    switch(command.op) {
      if (!slides) {
        spinal.core.is(VectorElementOp.SLIDEUP) { source := index1.resize(indexWidth + 1) - offset; keep := index1.resize(indexWidth + 1) >= offset }
        spinal.core.is(VectorElementOp.SLIDEDOWN) { source := index1.resize(indexWidth + 1) + offset }
        spinal.core.is(VectorElementOp.SLIDE1UP) { source := index1.resize(indexWidth + 1) - 1; scalar := index1 === 0 }
        spinal.core.is(VectorElementOp.SLIDE1DOWN) { source := index1.resize(indexWidth + 1) + 1; scalar := index1.resize(offsetWidth) + 1 === command.vl }
      }
      spinal.core.is(VectorElementOp.GATHER) { source := offset }
      spinal.core.is(VectorElementOp.GATHEREI16) { source := offset }
    }
    val selected = !compress || io.reads(0).rsp(index1.resize(log2Up(p.dlen)))
    val write1 = valid1 && keep && selected
    val inRange = source < command.vlmax.resize(indexWidth + 1)
    val sourceOffset = (source.resize(offsetWidth) << command.sew).resize(offsetWidth)
    val dest = compress ? count | index1.resize(offsetWidth)
    val destOffset = (dest << command.sew).resize(offsetWidth)
    when(permute) {
      io.reads(1).cmd.valid := write1 && inRange && !scalar
      io.reads(1).cmd.payload := word(command.vs2, sourceOffset)
    }
    when(permute && valid1 && compress && selected) { count := count + 1 }

    val valid2 = RegNext(write1) init(False)
    val last2 = RegNext(last1) init(False)
    val byte2 = RegNext(sourceOffset.resize(log2Up(p.beatBytes)))
    val destByte2 = RegNext(destOffset.resize(log2Up(p.beatBytes)))
    val address2 = RegNext(word(command.vd, destOffset))
    val zero2 = RegNext(!inRange)
    val scalar2 = RegNext(scalar)
    // vslide1up/vslide1down sign-extend the scalar to SEW (norm:vslide1up-vx_op)
    val data2 = scalar2 ? (if (elen == 64) command.scalar.asSInt.resize(64).asBits else command.scalar.resize(32)) |
      (zero2 ? B(0, elen bits) | (io.reads(1).rsp >> (byte2 << 3)).resize(elen))
    val replicated = if (elen == 64) command.sew.mux(U(0) -> fill(data2, 8), U(1) -> fill(data2, 16),
      U(2) -> fill(data2, 32), default -> fill(data2, 64)) else command.sew.mux(U(0) -> fill(data2, 8),
      U(1) -> fill(data2, 16), default -> fill(data2, 32))
    val bytes = if (elen == 64) command.sew.mux(U(0) -> B"x01", U(1) -> B"x03", U(2) -> B"x0F", default -> B"xFF") else
      command.sew.mux(U(0) -> B"0001", U(1) -> B"0011", default -> B"1111")
    val valid3 = RegNext(valid2) init(False)
    val last3 = RegNext(last2) init(False)
    val address3 = RegNext(address2)
    val data3 = RegNext(replicated)
    val mask3 = RegNext((bytes.resize(p.beatBytes) << destByte2).resize(p.beatBytes))
    when(permute) {
      io.write.valid := valid3
      io.write.address := address3
      io.write.data := data3
      io.write.mask := mask3
    }
  }

  // Word gather: fetch index words into a small FIFO, decoded; for each destination word read the selected source
  // words one per cycle, merge their bytes, then write the word with its active body bytes.
  val wordGather = beatGather generate new Area {
    val wordBytes = p.beatBytes
    val byteWidth = log2Up(wordBytes)
    val groupWords = 8 << p.beatWidth
    val srcWidth = log2Up(groupWords)
    val dWidth = offsetWidth - byteWidth
    val active = running && permute && permutation.wordwise
    val endByte = (command.vl.resize(offsetWidth) << command.sew).resize(offsetWidth)
    val lastWord = ((endByte - 1) >> byteWidth).resize(dWidth)
    val empty = command.vl === 0

    case class Entry() extends Bundle {
      val d = UInt(dWidth bits)
      val srcWord = Vec.fill(wordBytes)(UInt(srcWidth bits))
      val srcByte = Vec.fill(wordBytes)(UInt(byteWidth bits))
      val take, enable = Bits(wordBytes bits)
      val needed = Bits(groupWords bits)
    }
    val fifo = StreamFifo(Entry(), 4)
    val fetchWord = Reg(UInt(dWidth + 1 bits))
    val fetched = (fetchWord << byteWidth).resize(offsetWidth + 1) >= endByte.resize(offsetWidth + 1)
    val inflight = RegInit(False)
    val fetch = active && !empty && !fetched && fifo.io.availability > U(inflight).resized
    when(io.cmd.valid) { fetchWord := 0 }
    when(fetch) { fetchWord := fetchWord + 1 }
    inflight := fetch
    val fetchD = RegNext(fetchWord.resize(dWidth))
    when(active) {
      io.reads(0).cmd.valid := fetch
      io.reads(0).cmd.payload := word(command.vs1, (fetchWord.resize(dWidth) << byteWidth).resize(offsetWidth))
    }

    // Decode the index word: per destination byte its source word and byte, and whether it is written
    val rsp = io.reads(0).rsp
    val sews = 0 to log2Up(elen / 8)
    val decoded = fifo.io.push.payload
    decoded.d := fetchD
    val needed = Vec.fill(wordBytes)(Bits(groupWords bits))
    for (b <- 0 until wordBytes) {
      def at(s: Int) = {
        val e = b >> s
        val index = rsp(e * (8 << s), 8 << s bits).asUInt
        val inRange = index < command.vlmax.resize(widthOf(index) max widthOf(command.vlmax))
        val offset = ((index.resize(log2Up(p.vlen)) << s).resize(log2Up(p.vlen)) | U(b & ((1 << s) - 1), log2Up(p.vlen) bits))
        (inRange, offset)
      }
      val options = sews.map(at)
      val sel = command.sew
      val inRange = sel.muxListDc(sews.map(s => s -> options(s)._1))
      val offset = sel.muxListDc(sews.map(s => s -> options(s)._2))
      val globalByte = (fetchD << byteWidth).resize(offsetWidth) | U(b, offsetWidth bits)
      val element = (globalByte >> command.sew).resize(offsetWidth)
      val body = element < command.vl.resize(offsetWidth)
      val enabled = body && (command.unmasked || io.v0(element.resize(log2Up(p.vlen))))
      decoded.srcWord(b) := (offset >> byteWidth).resize(srcWidth)
      decoded.srcByte(b) := offset.resize(byteWidth)
      decoded.enable(b) := enabled
      decoded.take(b) := enabled && inRange
      needed(b) := (enabled && inRange) ? UIntToOh(decoded.srcWord(b), groupWords) | B(0, groupWords bits)
    }
    decoded.needed := needed.reduce(_ | _)
    fifo.io.push.valid := inflight
    fifo.io.flush := io.cmd.valid

    // One destination word at a time, one selected source word per cycle
    val dValid = RegInit(False)
    val dEntry = Reg(Entry())
    val pending = Reg(Bits(groupWords bits))
    val dFirst = Reg(Bool())
    val pick = OHMasking.first(pending)
    val remaining = pending & ~pick
    val dFinish = dValid && remaining === 0
    fifo.io.pop.ready := !dValid || dFinish
    when(dValid) { pending := remaining; dFirst := False }
    when(fifo.io.pop.fire) {
      dValid := True
      dEntry := fifo.io.pop.payload
      pending := fifo.io.pop.payload.needed
      dFirst := True
    } elsewhen(dFinish) { dValid := False }
    val pickWord = OHToUInt(pick).resize(srcWidth)
    when(active) {
      io.reads(1).cmd.valid := dValid && pending =/= 0
      io.reads(1).cmd.payload := word(command.vs2, (pickWord << byteWidth).resize(offsetWidth))
    }

    val mValid = RegNext(dValid && active) init(False)
    val mWord = RegNext(pickWord)
    val mRead = RegNext(pending =/= 0)
    val mFirst = RegNext(dFirst)
    val mLast = RegNext(dFinish)
    val mEntry = RegNext(dEntry)
    val acc = Reg(Bits(p.dlen bits))
    val source = io.reads(1).rsp.subdivideIn(8 bits)
    val merged = Bits(p.dlen bits)
    for (b <- 0 until wordBytes) {
      val hit = mRead && mEntry.take(b) && mEntry.srcWord(b) === mWord
      val base = mFirst ? B(0, 8 bits) | acc(b * 8, 8 bits)
      merged(b * 8, 8 bits) := hit ? source(mEntry.srcByte(b)) | base
    }
    when(mValid) { acc := merged }

    val wValid = RegNext(mValid && mLast) init(False)
    val wLast = RegNext(mValid && mLast && mEntry.d === lastWord) init(False)
    val wAddress = RegNext(word(command.vd, (mEntry.d << byteWidth).resize(offsetWidth)))
    val wData = RegNext(merged)
    val wMask = RegNext(mEntry.enable)
    when(wValid) {
      io.write.valid := True
      io.write.address := wAddress
      io.write.data := wData
      io.write.mask := wMask
    }
    val finish = wLast || active && empty
    when(finish) { running := False }
  }

  // The VRF holds every written element when done rises
  io.done := RegNext(writeback.last || permutation.last3 || (if (beatGather) wordGather.finish else False)) init(False)
  when(io.done) { busy := False }
}
