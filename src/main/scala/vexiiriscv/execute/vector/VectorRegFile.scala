package vexiiriscv.execute.vector

import spinal.core._
import spinal.lib._

// Byte-enabled vector storage with synchronous read-first ports; a v0 mask shadow unless clock-gated.
case class VectorRegFileParam(vlen: Int = 128,
                             dlen: Int = 64,
                             readPorts: Int = 3,
                             ramStyle: String = "distributed",
                             loadWritePort: Boolean = false,
                             clockGating: Boolean = false,
                             readMux: String = "flat",
                             readSliceBits: Int = 8) {
  assert(isPow2(vlen) && isPow2(dlen), "VLEN and DLEN must be powers of two")
  assert(dlen >= 32 && dlen <= vlen, "need 32 <= DLEN <= VLEN")
  assert(readPorts >= 1)
  assert(List("distributed", "block", "registers").contains(ramStyle))
  assert(VectorRegFileParam.readMuxes.contains(readMux), s"VRF read mux must be one of ${VectorRegFileParam.readMuxes.mkString(", ")}")
  assert(readMux == "flat" || clockGating, "a structured VRF read mux needs the clock-gated flop array")
  assert(isPow2(readSliceBits) && readSliceBits <= dlen)

  val regCount = 32
  val beatsPerReg = vlen / dlen
  val beatWidth = log2Up(beatsPerReg)
  val wordCount = regCount * beatsPerReg
  val addressWidth = log2Up(wordCount)
  val beatBytes = dlen / 8
  // Address bits decoded into the low one-hot term of a structured read mux; the rest form the high term
  val readLowBits = readMux match {
    case "flat" => 0
    case "local" | "tree16x4" => addressWidth - 2
    case "tree8x8" => (addressWidth + 1) / 2
  }

  def wordOf(vreg: Int, beat: Int): Int = vreg * beatsPerReg + beat
}

object VectorRegFileParam {
  // flat: one shared word decoder; local: predecoded terms, word selects formed in each slice;
  // tree16x4 and tree8x8: two-level muxes driven by the predecoded terms
  val readMuxes = List("flat", "local", "tree16x4", "tree8x8")
}

case class VrfReadPort(p: VectorRegFileParam) extends Bundle with IMasterSlave {
  val cmd = Flow(UInt(p.addressWidth bits))
  val rsp = Bits(p.dlen bits)

  override def asMaster(): Unit = {
    master(cmd)
    in(rsp)
  }
}

case class VrfWriteCmd(p: VectorRegFileParam) extends Bundle {
  val address = UInt(p.addressWidth bits)
  val data = Bits(p.dlen bits)
  val mask = Bits(p.beatBytes bits)
}

class VectorRegFile(val p: VectorRegFileParam) extends Component {
  import p._

  val io = new Bundle {
    val reads = Vec.fill(readPorts)(slave(VrfReadPort(p)))
    val write = slave(Flow(VrfWriteCmd(p)))
    val v0 = out Bits (vlen bits)
    val initHold = out Bool()
    val writeEvent = master(Flow(VrfWriteCmd(p)))
    // A second write port for load data, beside the unit write port
    val loadWrite = loadWritePort generate slave(Flow(VrfWriteCmd(p)))
    val loadWriteEvent = loadWritePort generate master(Flow(VrfWriteCmd(p)))
  }

  val initializer = new Area {
    val counter = Reg(UInt(addressWidth + 1 bits)) init(0)
    val done = counter.msb
    when(!done) {
      counter := counter + 1
    }
    io.initHold := !done
  }

  // The clear owns the write port until every word (including the v0 shadow) has been zeroed.
  val writePort = Flow(VrfWriteCmd(p))
  writePort := io.write
  when(io.initHold) {
    writePort.valid := True
    writePort.address := initializer.counter.resized
    writePort.data := 0
    writePort.mask.setAll()
  }
  io.writeEvent := writePort
  // The hazard checks keep the two ports on different registers; a same-word write would keep the load data
  val loadPort = loadWritePort generate new Area {
    val port = Flow(VrfWriteCmd(p))
    port := io.loadWrite
    when(io.initHold) { port.valid := False }
    io.loadWriteEvent := port
    assert(!(port.valid && writePort.valid && port.address === writePort.address), "VRF unit and load write the same word")
  }
  val writePorts = Seq(writePort) ++ (if (loadWritePort) Seq(loadPort.port) else Nil)

  // Two write ports: a flop array, written by both ports and read like the single-port memory
  val flops = (loadWritePort && !clockGating) generate new Area {
    val words = Vec.fill(wordCount)(Reg(Bits(dlen bits)))
    for (port <- writePorts; w <- 0 until wordCount; byte <- 0 until beatBytes) {
      when(port.valid && port.address === w && port.mask(byte)) {
        words(w)(byte * 8, 8 bits) := port.data(byte * 8, 8 bits)
      }
    }
    for (port <- io.reads) {
      port.rsp := RegNextWhen(words(port.cmd.payload), port.cmd.valid && !io.initHold)
    }
  }

  // Clock gating: a flop array with one gate per word byte, clocked only when written, so no hold mux and no v0 shadow
  val gated = clockGating generate new Area {
    val words = for (w <- 0 until wordCount) yield new Area {
      val hits = writePorts.map(port => port.valid && port.address === w)
      // The hazard checks keep the ports on different words; the last port that hits supplies the data
      val data = writePorts.zip(hits).tail.foldLeft(writePorts.head.data) { case (d, (port, hit)) => Mux(hit, port.data, d) }
      val bytes = for (byte <- 0 until beatBytes) yield {
        val enable = writePorts.zip(hits).map { case (port, hit) => hit && port.mask(byte) }.orR
        VectorClockGate.domain(enable)(RegNext(data(byte * 8, 8 bits)))
      }
      val value = Cat(bytes) // byte 0 in the LSBs
    }
    val table = Vec(words.map(_.value))
    if (readMux == "flat") for (port <- io.reads) {
      port.rsp := RegNextWhen(table(port.cmd.payload), port.cmd.valid && !io.initHold)
    }
    // Each read sends predecoded address terms to slices of readSliceBits bits; the slices stay separate modules
    val structured = readMux != "flat" generate new Area {
      val ports = for (port <- io.reads) yield new Area {
        val decode = new VectorRegFileReadDecode(addressWidth, readLowBits)
        decode.io.address := port.cmd.payload
        val slices = for (s <- 0 until dlen / readSliceBits) yield {
          val slice = new VectorRegFileReadSlice(readMux, wordCount, readSliceBits, 1 << readLowBits)
          slice.io.words := Vec(words.map(_.value(s * readSliceBits, readSliceBits bits)))
          slice.io.low := decode.io.low
          slice.io.high := decode.io.high
          slice.io.data
        }
        port.rsp := RegNextWhen(Cat(slices), port.cmd.valid && !io.initHold)
      }
    }
    io.v0 := Cat(words.take(beatsPerReg).map(_.value))
  }

  val storage = (!loadWritePort && !clockGating) generate new Area {
    val ram = Mem.fill(wordCount)(Bits(dlen bits))
    ram.addAttribute("ram_style", ramStyle)
    ram.write(
      address = writePort.address,
      data = writePort.data,
      enable = writePort.valid,
      mask = writePort.mask
    )

    val reads = for (port <- io.reads) yield new Area {
      port.rsp := ram.readSync(
        address = port.cmd.payload,
        enable = port.cmd.valid && !io.initHold,
        readUnderWrite = readFirst
      )
    }
  }

  // Shadow copy of v0 (words 0 until beatsPerReg), kept in flops.
  val v0Shadow = !clockGating generate new Area {
    val value = Reg(Bits(vlen bits))
    for (port <- writePorts) {
      val hitsV0 = port.valid && (port.address >> beatWidth) === 0
      val beat = if (beatWidth == 0) U(0, 1 bits) else port.address.resize(beatWidth)

      for (b <- 0 until beatsPerReg; byte <- 0 until beatBytes) {
        when(hitsV0 && beat === b && port.mask(byte)) {
          value(b * dlen + byte * 8, 8 bits) := port.data(byte * 8, 8 bits)
        }
      }
    }
    io.v0 := value
  }
}

// One-hot terms of the low address bits and of the remaining high bits.
class VectorRegFileReadDecode(addressWidth: Int, lowBits: Int) extends Component {
  val io = new Bundle {
    val address = in UInt (addressWidth bits)
    val low = out Bits (1 << lowBits bits)
    val high = out Bits (1 << (addressWidth - lowBits) bits)
  }
  io.low := UIntToOh(io.address(0, lowBits bits))
  io.high := UIntToOh(io.address(lowBits, addressWidth - lowBits bits))
  definition.addTag(new AttributeFlag("keep_hierarchy"))
}

// Read mux for a slice of every word; word w = high * lowCount + low. Kept as a module so synthesis
// cannot share its word selects with the other slices.
class VectorRegFileReadSlice(style: String, wordCount: Int, width: Int, lowCount: Int) extends Component {
  val highCount = wordCount / lowCount
  val io = new Bundle {
    val words = in Vec (Bits(width bits), wordCount)
    val low = in Bits (lowCount bits)
    val high = in Bits (highCount bits)
    val data = out Bits (width bits)
  }
  def gate(data: Bits, enable: Bool): Bits = data & B(width bits, default -> enable)
  def word(h: Int, l: Int): Bits = io.words(h * lowCount + l)

  style match {
    case "local" =>
      val select = Bits(wordCount bits)
      for (h <- 0 until highCount; l <- 0 until lowCount) select(h * lowCount + l) := io.low(l) && io.high(h)
      io.data := (0 until wordCount).map(w => gate(io.words(w), select(w))).reduceBalancedTree(_ | _)
    case "tree16x4" | "tree8x8" =>
      val groups = for (h <- 0 until highCount) yield (0 until lowCount).map(l => gate(word(h, l), io.low(l))).reduceBalancedTree(_ | _)
      io.data := groups.zipWithIndex.map { case (g, h) => gate(g, io.high(h)) }.reduceBalancedTree(_ | _)
  }
  definition.addTag(new AttributeFlag("keep_hierarchy"))
}

// Register inputs and read responses to measure register-to-register paths through the storage.
class VectorRegFileOoc(p: VectorRegFileParam, registerV0: Boolean = false) extends Component {
  val io = new Bundle {
    val reads = Vec.fill(p.readPorts)(slave(VrfReadPort(p)))
    val write = slave(Flow(VrfWriteCmd(p)))
    val loadWrite = p.loadWritePort generate slave(Flow(VrfWriteCmd(p)))
    val v0 = out Bits (p.vlen bits)
    val initHold = out Bool()
  }
  setDefinitionName("VectorRegFileOoc")

  val vrf = new VectorRegFile(p)
  vrf.io.write << io.write.stage()
  if (p.loadWritePort) vrf.io.loadWrite << io.loadWrite.stage()
  for ((outer, inner) <- io.reads.zip(vrf.io.reads)) {
    inner.cmd << outer.cmd.stage()
    outer.rsp := RegNext(inner.rsp)
  }
  io.v0 := (if (registerV0) RegNext(vrf.io.v0) else vrf.io.v0)
  io.initHold := vrf.io.initHold
}

// Arguments: outDir vlen dlen name:readPorts:ramStyle[:option ...] ...
// Options: load (second write port), gated (clock-gated flops), regv0, mux=<read mux>, slice=<bits>.
object VectorRegFileGen extends App {
  assert(args.length >= 4, "usage: outDir vlen dlen name:readPorts:ramStyle[:option ...] ...")
  val outDir = args(0)
  val vlen = args(1).toInt
  val dlen = args(2).toInt
  for (variant <- args.drop(3)) {
    val name :: readPorts :: ramStyle :: options = variant.split(":").toList
    val values = options.filter(_.contains("=")).map(_.split("=", 2)).map(a => a(0) -> a(1)).toMap
    val flags = options.filterNot(_.contains("=")).toSet
    assert((flags -- Set("load", "gated", "regv0")).isEmpty && (values.keySet -- Set("mux", "slice")).isEmpty, s"unknown option in $variant")
    val p = VectorRegFileParam(vlen, dlen, readPorts.toInt, ramStyle, loadWritePort = flags("load"), clockGating = flags("gated"),
      readMux = values.getOrElse("mux", "flat"), readSliceBits = values.getOrElse("slice", "8").toInt)
    SpinalConfig(
      mode = Verilog,
      targetDirectory = s"$outDir/$name/rtl"
    ).generate(new VectorRegFileOoc(p, registerV0 = flags("regv0")))
  }
}
