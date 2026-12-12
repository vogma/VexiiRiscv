package vexiiriscv.tester

import rvls.spinal.{FileBackend, RvlsBackend}
import spinal.core._
import spinal.core.sim._
import spinal.core.fiber.Fiber
import spinal.lib.Stream
import spinal.lib.bus.amba4.axi.{Axi4, Axi4ReadOnly}
import spinal.lib.bus.amba4.axi.sim.{Axi4ReadOnlyMonitor, Axi4ReadOnlySlaveAgent, Axi4WriteOnlyMonitor, Axi4WriteOnlySlaveAgent}
import spinal.lib.{CheckSocketPort, DoCmd}
import spinal.lib.bus.misc.{AddressMapping, SizeMapping}
import spinal.lib.bus.tilelink.{Arbiter, M2sTransfers, NodeParameters, S2mAgent, S2mParameters, S2mSupport, S2mTransfers, SizeRange}
import spinal.lib.bus.tilelink.sim.{Checker, MemoryAgent, TransactionA}
import spinal.lib.bus.wishbone.Wishbone
import spinal.lib.com.jtag.sim.{JtagRemote, JtagTcp}
import spinal.lib.misc.Elf
import spinal.lib.misc.aia.ImsicFileInfo
import spinal.lib.misc.plugin.Hostable
import spinal.lib.misc.test.DualSimTracer
import spinal.lib.sim.{FlowDriver, SparseMemory, StreamDriver, StreamMonitor, StreamReadyRandomizer}
import spinal.lib.system.tag.{MemoryTransfers, PmaRegion}
import spinal.lib.wishbone.sim.{WishboneDriver, WishboneMonitor, WishboneTransaction}
import vexiiriscv._
import vexiiriscv.execute.cfu.{CfuPlugin, CfuRsp}
import vexiiriscv.execute.lsu.{LsuCachelessAxi4Plugin, LsuCachelessPlugin, LsuCachelessWishbonePlugin, LsuL1, LsuL1Axi4Plugin, LsuL1Plugin, LsuL1TlPlugin, LsuL1WishbonePlugin, LsuPlugin}
import vexiiriscv.fetch.{FetchCachelessPlugin, FetchL1Plugin, PcService}
import vexiiriscv.misc.{EmbeddedRiscvJtag, ImsicPlugin, PrivilegedPlugin, TrapPlugin}
import vexiiriscv.execute.vector.VectorPlugin
import vexiiriscv.test.WhiteboxerPlugin
import vexiiriscv.test.VectorReportSignals
import vexiiriscv.test.VectorPerformanceSignals
import vexiiriscv.regfile.RegFilePlugin
import vexiiriscv.riscv.{IntRegFile, Riscv}
import vexiiriscv.test.konata.Backend
import vexiiriscv.test.{EmulatedDevice, ImsicPeripheralEmulator, IoDeviceManager, PeripheralEmulator, VexiiRiscvProbe}

import java.io.{File, IOException, PrintWriter}
import java.net.{ServerSocket, Socket}
import java.nio.ByteBuffer
import java.util.{Locale, Scanner}
import scala.collection.mutable
import scala.collection.mutable.ArrayBuffer

class VectorSystemSignals(core: VexiiRiscv, plugin: VectorPlugin) extends Area {
  private val v = plugin.logic
  private val p = core.host[PrivilegedPlugin].hart(0)
  def tap[T <: Data](d: T): T = CombInit(d).simPublic()
  val valid = tap(v.e0.isValid && v.e0(plugin.SEL))
  val dataValid = tap(valid && (if (plugin.memoryCheck) !v.e0(plugin.MEM) || !v.e0(v.DESCRIPTOR).check.enable else True))
  val pc = tap(Global.expendPc(v.e0(Global.PC), 64))
  val mem = tap(v.e0(plugin.MEM))
  val rsp = tap(v.memory.port.rsp)
  val index = tap(v.memory.complete(v.DESCRIPTOR).index)
  val resume = tap(v.memory.resume)
  val armed = tap(v.memory.armed)
  val trim = tap(v.memory.trim)
  val enabled = tap(p.m.status.mie || !p.withMachinePrivilege)
  val allowInterrupts = tap(core.host[PrivilegedPlugin].api.harts(0).allowInterrupts)
  val haltRequest = tap(if(core.host[PrivilegedPlugin].p.withDebug) p.debug.bus.haltReq else False)
  val debugMode = tap(p.debugMode)
  val timerEnabled = tap(p.spec.interrupt.find(_.id == 7).get.cond)
  val softwareEnabled = tap(p.spec.interrupt.find(_.id == 3).get.cond)
  val epc = tap(v.whitebox.trapEpc)
  val vs = tap(core.host[vexiiriscv.execute.vector.VectorCsrService].vs)
  val vstart = tap(core.host[vexiiriscv.execute.vector.VectorCsrService].vstart)
  val vl = tap(core.host[vexiiriscv.execute.vector.VectorCsrService].vl)
}

/**
 * In the power harness the cores are elaborated
 * exactly as vexiiriscv.Generate does (native LSU-L1 ports, no LsuL1TlPlugin), and the native bus is
 * bridged to TileLink here, outside the core.
 */
class TestBenchDut(
    plugins : scala.collection.Seq[scala.collection.Seq[Hostable]],
    vectorPerfTrace: Boolean = false,
    powerHarness : Boolean = false,
    powerGl : Boolean = false
) extends Component {
  // The TileLink opcode enums are named A..D, and Spinal allocates names case-insensitively in a
  // scope every module shares, so a core signal named `a` (FpuSqrt) would be renamed `a_1` and the
  // core would no longer match the hardened RTL by name. Rename the enums for this elaboration.
  if (powerHarness) {
    import spinal.lib.bus.tilelink.Opcode
    Opcode.A.setName("TlOpcodeA"); Opcode.B.setName("TlOpcodeB"); Opcode.C.setName("TlOpcodeC"); Opcode.D.setName("TlOpcodeD")
  }
  val cores = plugins.map(VexiiRiscv(_))
  // The Verilog bind in shadow.sv observes this input and dumps SRAM counters.
  val powerGlSnapshot = powerGl generate (in UInt(32 bits)).simPublic()

  val signal = Fiber patch {
    // The simulation drives the core inputs; clock-gate enables can make them vital, so allow them undriven
    cores.foreach(_.getAllIo.foreach { io => io.simPublic(); if (io.isInput) io.addTag(allowFloating) })
  }

  val vectorSystem = Fiber patch {
    cores.map(core => core.rework { core.database on {
      core.host.get[VectorPlugin].filter(_.withMemory && !powerHarness).map(plugin => new VectorSystemSignals(core, plugin).setName("vectorSystem"))
    }})
  }

  val vectorReports = Fiber patch {
    cores.map(core => core.rework { core.database on {
      core.host.get[VectorPlugin].filter(_ => !powerHarness).map(plugin => new VectorReportSignals(plugin).setName("vectorReports"))
    }})
  }

  val vectorPerformance = Fiber patch {
    cores.map(core => core.rework { core.database on {
      if(vectorPerfTrace) Some(new VectorPerformanceSignals(core.host[VectorPlugin]).setName("vectorPerformance")) else None
    }})
  }

  val lsuL1TlBus = Fiber patch {
    val buses = powerHarness match {
      case false => cores.flatMap(_.host.get[LsuL1TlPlugin].map(_.bus.get))
      case true => cores.flatMap(_.host.get[LsuL1Plugin].map { l1 =>
        val tl = l1.logic.bus.toTilelink()
        tl.setName("lsuL1Tl_" + l1.logic.bus.getName())
        tl.simPublic()
        // The simulation agents drive the slave side of this bridge, as for the core inputs.
        val slaveDriven = Seq(tl.a.ready, tl.d.valid) ++ tl.d.payload.flatten ++
          Option(tl.b).toSeq.flatMap(b => b.valid +: b.payload.flatten) ++
          Option(tl.c).map(_.ready) ++ Option(tl.e).map(_.ready)
        slaveDriven.foreach(_.addTag(allowFloating))
        tl
      })
    }
    buses.size match {
      case 0 => None
      case 1 => Some(buses.head)
      case _ =>
        val ref = buses.head.p

        val m2s = Arbiter.downMastersFrom(buses.map(_.p.node.m))
        val s2m = m2s.withBCE match {
          case true => S2mParameters(
            List(
              S2mAgent(
                name = null,
                sinkId = SizeMapping(0, BigInt(1) << ref.sinkWidth),
                emits = S2mTransfers(
                  probe = m2s.emits.acquireB mincover m2s.emits.acquireT
                ),
              ),
            )
          )
          case false => S2mParameters.none()
        }

        val upNodes = buses.map { bus =>
          val support = S2mSupport(S2mTransfers(probe = bus.p.node.m.emits.acquireB mincover bus.p.node.m.emits.acquireT))

          NodeParameters(bus.p.node.m, Arbiter.upSlaveFrom(s2m, support))
        }
        val arbiter = Arbiter(upNodes, NodeParameters(m2s, s2m))

        arbiter.io.ups.zip(buses).foreach { case (up, bus) => up << bus }
        arbiter.io.down.simPublic()
        Some(arbiter.io.down)
    }
  }
}

/**
 * This is the main VexiiRiscv testbench, you can invoke it from command line and is based on the TestOptions class
 */
object TestBench extends App {
  doIt()

  def paramToPlugins(param : ParamSimple, hartId : Int = 0, systemHartCount : Int = 0, powerHarness : Boolean = false): ArrayBuffer[Hostable] = {
    val ret = param.plugins(hartId)
    if(param.lsuL1Bus == LsuL1BusEnum.native) ret.collectFirst{case p : LsuL1Plugin => p}.foreach{ p =>
      p.ackIdWidth = 8
      p.probeIdWidth = log2Up(p.writebackCount)
      if(!powerHarness) ret  += new LsuL1TlPlugin
    }
    val regions = ArrayBuffer(
      new PmaRegion{
        override def mapping: AddressMapping = SizeMapping(0x80000000l, (1l << param.physicalWidth) - 0x80000000l)
        override def transfers: MemoryTransfers = M2sTransfers(
          get = SizeRange.all,
          putFull = SizeRange.all
        )
        override def isMain: Boolean = true
        override def isExecutable: Boolean = true
      },
      new PmaRegion{
        override def mapping: AddressMapping = SizeMapping(0x10000000l, 0x10000000l)
        override def transfers: MemoryTransfers = M2sTransfers(
          get = SizeRange.all,
          putFull = SizeRange.all
        )
        override def isMain: Boolean = false
        override def isExecutable: Boolean = true
      },
      new PmaRegion{
        override def mapping: AddressMapping = SizeMapping(0x1000, 0x1000)
        override def transfers: MemoryTransfers = M2sTransfers(
          get = SizeRange.all,
          putFull = SizeRange.all
        )
        override def isMain: Boolean = true
        override def isExecutable: Boolean = true
      }
    )
    // A non-cacheable window of the RAM-backed IO device that takes only 1- to 4-byte accesses
    if (param.narrowIoWindow) {
      def ioRegion(base: Long, size: Long, maxBytes: Int) = new PmaRegion {
        override def mapping: AddressMapping = SizeMapping(base, size)
        override def transfers: MemoryTransfers = M2sTransfers(get = SizeRange(1, maxBytes), putFull = SizeRange(1, maxBytes))
        override def isMain: Boolean = false
        override def isExecutable: Boolean = false
      }
      regions(1) = ioRegion(0x10000000L, 0x21000L, 64)
      regions.insert(2, ioRegion(0x10021000L, 0x1000L, 4), ioRegion(0x10022000L, 0x10000000L - 0x22000L, 64))
    }
    def imsicRegion(addressMapping: SizeMapping) = new PmaRegion {
      override def mapping: AddressMapping = addressMapping
      override def transfers: MemoryTransfers = M2sTransfers(
        get = SizeRange(4),
        putFull = SizeRange(4)
      )
      override def isMain: Boolean = false
      override def isExecutable: Boolean = false
    }
    if (param.privParam.withImsic) {
      val hartCount = systemHartCount max param.hartCount
      regions += imsicRegion(SizeMapping(0x24000000L, hartCount * 0x1000L))
      if (param.privParam.withSupervisor) regions += imsicRegion(SizeMapping(0x28000000L, hartCount * 0x40000L))
    }
    // The power harness uses vexiiriscv.Generate's PMA (ParamSimple.defaultPma): the bench's extra
    // 0x1000 region would change the PMA decode in the core.
    if (powerHarness) ParamSimple.setPma(ret)
    ret.foreach{
      case p: FetchCachelessPlugin if !powerHarness => p.regions.load(regions)
      case p: LsuCachelessPlugin if !powerHarness => p.regions.load(regions)
      case p: FetchL1Plugin if !powerHarness => p.regions.load(regions)
      case p: LsuPlugin if !powerHarness => p.ioRegions.load(regions)
      case p: LsuL1Plugin if !powerHarness => p.regions.load(regions)
      case p: EmbeddedRiscvJtag => p.debugCd = ClockDomain.current.copy(reset = Bool().setName("debugReset"))
      case _ =>
    }

    ret
  }

  def makeDut(param : ParamSimple, cpuCount : Int, vectorPerfTrace: Boolean = false, powerHarness : Boolean = false, powerGl : Boolean = false): TestBenchDut = {
    require(cpuCount >= 1, "cpuCount must be at least 1")
    if (powerHarness) {
      require(cpuCount == 1, "--power-harness supports one CPU")
      require(param.lsuL1Enable && param.lsuL1Bus == LsuL1BusEnum.native && !param.lsuL1Coherency, "--power-harness needs a non-coherent native LSU L1 bus")
    }
    if (cpuCount > 1) {
      require(param.fetchBus == FetchBusEnum.native, "Only native fetch bus supported multicore TestBench")
      require(param.lsuBus == LsuBusEnum.native, "Only native LSU bus supported multicore TestBench")
      if (param.lsuL1Enable) require(param.lsuL1Bus == LsuL1BusEnum.native, "Only native LSU L1 bus supported multicore TestBench")
    }
    new TestBenchDut(
      (0 until cpuCount).map(hartId => paramToPlugins(param, hartId * param.hartCount, cpuCount * param.hartCount, powerHarness)),
      vectorPerfTrace,
      powerHarness,
      powerGl
    )
  }

  def doIt(param : ParamSimple = new ParamSimple()) {
    val testOpt = new TestOptions()
    var cpuCount = 1

    val genConfig = SpinalConfig()
    val simConfig = SpinalSimConfig()
    simConfig.withTestFolder
    simConfig.withConfig(genConfig)
    simConfig.withWave

    assert(new scopt.OptionParser[Unit]("VexiiRiscv") {
      help("help").text("prints this usage text")
      opt[Int]("cpu-count").action { (v, c) => cpuCount = v }
        .text("Number of TestBench CPU instances; default: 1.")
      simConfig.addOptions(this)
      testOpt.addOptions(this)
      param.addOptions(this)
    }.parse(args, ()).nonEmpty)

    // Fix CPU count
    if(cpuCount > 1 && param.lsuL1Enable) param.lsuL1Coherency = true

    if(simConfig._backend == SpinalSimBackendSel.VERILATOR){
      if (testOpt.powerSaif) {
        // SAIF is optional. Keep the standard simulator build independent of the patched API.
        val enable = simConfig.getClass.getMethods.find(_.getName == "withSaifWave").getOrElse(
          throw new IllegalArgumentException("--power-saif requires SpinalSim with SAIF support via SPINALHDL_PATH"))
        enable.invoke(simConfig)
      } else simConfig.withFstWave
    }
    testOpt.powerGlDir.foreach { dir =>
      require(testOpt.powerHarness && !testOpt.dualSim, "--power-gl needs --power-harness and a single simulation")
      require(simConfig._backend == SpinalSimBackendSel.VERILATOR, "--power-gl needs Verilator")
      for (name <- Seq("VexiiRiscv_gl.v", "stdcells.v", "gl_sram.sv", "sram_wrappers.sv", "shadow.sv")) {
        val source = new File(dir, name)
        require(source.isFile, s"missing gate-level source: $source")
        simConfig.addRtl(source.getAbsolutePath)
      }
      simConfig.addSimulatorFlag("--x-initial 0")
      simConfig.addSimulatorFlag("-Wno-PINMISSING -Wno-MULTIDRIVEN")
      simConfig.fewOptimisation
      sys.env.get("POWER_GL_CACHE_PATH").foreach(simConfig.cachePath)
      if (testOpt.powerSaif) simConfig.addSimulatorFlag("--trace-underscore")
      if (!testOpt.traceWave) simConfig._waveFormat = spinal.sim.WaveFormat.NONE
    }

    println(s"With Vexiiriscv parm :\n - ${param.getName()}")
    val compiled = TestBench.synchronized { // To avoid to many calls at the same time
      simConfig.compile(makeDut(param, cpuCount, testOpt.vectorPerfTrace, testOpt.powerHarness, testOpt.powerGlDir.nonEmpty))
    }
    testOpt.test(compiled)
    Thread.sleep(10)
  }
}

/**
 * This class store a bunch of options about how to run a VexiiRiscv testbench, including which binaries need to be loaded in memory.
 *
 * It also include a "test" function actually contains the simulation code itself, and when invoked will run the whole simulation.
 */
class TestOptions {
  var dualSim = false // Double simulation, one ahead of the other which will trigger wave capture of the second simulation when it fail
  var traceWave = false
  var powerSaif = false
  var powerHarness = false
  var powerGlDir = Option.empty[File]
  var powerGlSmokeCycles = Option.empty[Long]
  var lsuTlLog = Option.empty[String]
  var traceKonata = false
  var traceRvlsLog = false
  var traceSpikeLog = false
  var printStats = false
  var withProbe = true
  var withStdIn = true
  var simSpeedPrinter = Option.empty[Double]
  var withRvls = new File(sys.env.getOrElse("MILL_WORKSPACE_ROOT", "."), "ext/rvls/build/apps/rvls.so").exists()
  var withRvlsCheck = withRvls
  var failAfter, passAfter = Option.empty[Long]
  var startSymbol = Option.empty[String]
  var startSymbolOffset = 0l
  val hartStartSymbol = mutable.Map[Int, String]()
  val bins = ArrayBuffer[(Long, File)]()
  val u32s = ArrayBuffer[(Long, Int)]()
  val elfs = ArrayBuffer[File]()
  var testName = Option.empty[String]
  val hartRegisterValues = mutable.LinkedHashMap[(Int, Int), BigInt]()
  var passSymbolName = "pass"
  var failSymbolName = "fail"
  val hartPassSymbolNames = mutable.Map[Int, String]()
  val hartFailSymbolNames = mutable.Map[Int, String]()
  var passPolicy = "all"
  var failPolicy = "any"
  val fsmTasksGen = mutable.Queue[() => FsmTask]()
  var ibusReadyFactor = 1.01f
  var ibusBaseLatency = 0
  var dbusReadyFactor = 1.01f
  var dbusBaseLatency = 0
  var seed = 2
  var vectorSystemTrace = false
  var vectorPerfTrace = false
  var vectorDeferReports = -1
  var vectorDeferMemory = -1
  var vectorDeferHold = 0
  var vectorDeferEarly = false
  var vectorDeferFault = ""
  var vectorIrqInject = false
  var jtagRemote = false
  var spawnProcess = Option.empty[String]

  def getTestName() = testName.getOrElse("test")

  if(!withRvls) SpinalWarning("RVLS not detected")

  def addElf(f : File) : this.type = { elfs += f; this }
  def setFailAfter(time : Long) : this.type = { failAfter = Some(time); this }

  def addRegisterValueMapping(hartId: Int, values : Map[String, BigInt]) = {
    values.foreach { case(name, value) =>
      assert(name.startsWith("x") && name.length > 1)
      hartRegisterValues((hartId, name.drop(1).toInt)) = value
    }
  }

  def addOptions(parser : scopt.OptionParser[Unit]): Unit = {
    import parser._
    opt[String]("name").action { (v, c) => testName = Some(v) }
      .text("Name of the test and its simulation workspace; default: test.")
    opt[Unit]("dual-sim").action { (v, c) => dualSim = true }
      .text("Run a shadow simulation and capture its trace when the primary simulation fails.")
    opt[Unit]("with-wave").action { (v, c) => traceWave = true }
      .text("Enable waveform capture when tracing is enabled.")
    opt[Unit]("power-saif").action { (v, c) => powerSaif = true; traceWave = true }
      .text("Trace SAIF switching activity (Verilator >= 5.036, patched SpinalSim). Every write to the peripheral POWER_MARKER (0x100000C0) closes the current file and opens segNNNNNN.saif; segments.tsv lists them.")
    opt[Unit]("power-harness").action { (v, c) => powerHarness = true }
      .text("Gate-level power harness: elaborate the core as vexiiriscv.Generate does (native LSU-L1 bus, TileLink bridge outside the core) and boot from the reset vector through a jump to the start symbol written there, instead of forcing the PC after reset.")
    opt[File]("power-gl").action { (v, c) => powerGlDir = Some(v) }
      .text("Attach the prepared routed netlist as a checked shadow of the power harness.")
    opt[Long]("power-gl-smoke-cycles").validate(v => if (v > 0 && v <= 1000000) success else failure("expected 1–1000000 cycles"))
      .action { (v, c) => powerGlSmokeCycles = Some(v) }
      .text("End the gate-level smoke test after this many cycles.")
    opt[String]("lsu-tl-log").action { (v, c) => lsuTlLog = Some(v) }
      .text("Log every TileLink A-channel transaction of the LSU-L1 memory agent (cycle, opcode, source, address, size, data) to the given file.")
    opt[Unit]("with-konata").action { (v, c) => traceKonata = true }
      .text("Enable Konata instruction tracing.")
    opt[Unit]("with-rvls-log").action { (v, c) => traceRvlsLog = true }
      .text("Write the RVLS trace log.")
    opt[Unit]("with-spike-log").action { (v, c) => traceSpikeLog = true }
      .text("Enable RVLS Spike-compatible debug logging.")
    opt[Unit]("no-stdin").action { (v, c) => withStdIn = false }
      .text("Disable simulated standard input.")
    opt[Unit]("print-stats").action { (v, c) => printStats = true }
      .text("Print probe statistics when the simulation ends.")
    opt[Unit]("trace-all").action { (v, c) => traceRvlsLog = true; traceKonata = true; traceWave = true; traceSpikeLog = true; printStats = true }
      .text("Enable all available traces and print simulation statistics.")
    opt[Unit]("no-probe").action { (v, c) => withProbe = false; }
      .text("Disable the VexiiRiscv simulation probe.")
    opt[Unit]("no-rvls-check").action { (v, c) => withRvlsCheck = false;  }
      .text("Disable RVLS instruction checking.")
    opt[Long]("fail-after").action { (v, c) => failAfter = Some(v) }
      .text("Fail the simulation after the specified simulation time.")
    opt[Long]("pass-after").action { (v, c) => passAfter = Some(v) }
      .text("Pass the simulation after the specified simulation time.")
    opt[Double]("sim-speed-printer").action { (v, c) => simSpeedPrinter = Some(v) }
      .text("Print simulation speed periodically; period in seconds, default: 1.0.")
    opt[Seq[String]]("load-bin").unbounded().action { (v, c) => bins += java.lang.Long.parseLong(v(0).replace("0x", ""), 16) -> new File(v(1)) }
      .text("Load a binary at ADDRESS,FILE; repeatable; hexadecimal addresses are supported.")
    opt[Seq[String]]("load-u32").unbounded().action { (v, c) => u32s += java.lang.Long.parseLong(v(0).replace("0x", ""), 16) -> java.lang.Integer.parseInt(v(1).replace("0x", ""), 16) }
      .text("Write a 32-bit VALUE at ADDRESS; use ADDRESS,VALUE and repeat as needed.")
    opt[String]("load-elf").unbounded().action { (v, c) => elfs += new File(v) }
      .text("Load an ELF file; repeatable.")
    opt[String]("start-symbol").action { (v, c) => startSymbol = Some(v) }
      .text("Set the initial program counter to SYMBOL from each loaded ELF.")
    opt[Map[Int, String]]("hart-start-symbol").unbounded().action { (v, c) => hartStartSymbol ++= v }
      .text("Override the start symbol per hart using HART=SYMBOL; repeatable.")
    opt[(Int, Map[String, BigInt])]("hart-register").unbounded().action { case ((h, v), c) => addRegisterValueMapping(h, v) }
      .text("Initialize integer registers using HART=xN=VALUE,...; repeatable.")
    opt[String]("pass-symbol").action { (v, c) => passSymbolName = v }
      .text("Set the default software pass symbol; default: pass.")
    opt[String]("fail-symbol").action { (v, c) => failSymbolName = v }
      .text("Set the default software fail symbol; default: fail.")
    opt[Map[Int, String]]("hart-pass-symbol").unbounded().action { (v, c) => hartPassSymbolNames ++= v }
      .text("Override the pass symbol per hart using HART=SYMBOL; repeatable.")
    opt[Map[Int, String]]("hart-fail-symbol").unbounded().action { (v, c) => hartFailSymbolNames ++= v }
      .text("Override the fail symbol per hart using HART=SYMBOL; repeatable.")
    opt[String]("pass-policy").action { (v, c) => passPolicy = v }
      .text("Pass when any or all harts reach pass; accepted values: any, all; default: all.")
    opt[String]("fail-policy").action { (v, c) => failPolicy = v }
      .text("Fail when any or all harts reach fail; accepted values: any, all; default: any.")
    opt[Long]("start-symbol-offset").action { (v, c) => startSymbolOffset = v }
      .text("Add an address offset to the selected start symbol; default: 0.")
    opt[Double]("ibus-ready-factor").unbounded().action { (v, c) => ibusReadyFactor = v.toFloat }
      .text("Set the instruction-bus ready/response randomization factor; default: 1.01.")
    opt[Double]("dbus-ready-factor").unbounded().action { (v, c) => dbusReadyFactor = v.toFloat }
      .text("Set the data-bus ready/response randomization factor; default: 1.01.")
    opt[Unit]("vector-irq-inject").action { (v, c) => vectorIrqInject = true }
      .text("Schedule CLINT inputs during labelled vector interrupt tests.")
    opt[Unit]("vector-system-trace").action { (v, c) => vectorSystemTrace = true }
      .text("Record vector execution, retry and enabled interrupt events.")
    opt[Unit]("vector-perf-trace").action { (v, c) => vectorPerfTrace = true }
      .text("Record queued vector commands, execution and boundary waits (requires a vector queue).")
    opt[Int]("vector-defer-reports").validate(v => if(v >= 0 && v < Int.MaxValue) success else failure("vector report delay must be nonnegative and below Int.MaxValue"))
      .action { (v, c) => vectorDeferReports = v }
      .text("Delay tagged vector arithmetic reports by up to this many cycles, preserving FIFO order.")
    opt[Int]("vector-defer-memory").validate(v => if(v >= 0 && v < Int.MaxValue) success else failure("vector memory report delay must be nonnegative and below Int.MaxValue"))
      .action { (v, c) => vectorDeferMemory = v }
      .text("Delay eligible vector memory reports by up to this many cycles; also tag vector arithmetic.")
    opt[Int]("vector-defer-hold").validate(v => if(v >= 0 && v < Int.MaxValue) success else failure("vector memory report hold must be nonnegative and below Int.MaxValue"))
      .action { (v, c) => vectorDeferHold = v }
      .text("Hold the first eligible vector memory report for exactly this many cycles.")
    opt[Unit]("vector-defer-early").action { (v, c) => vectorDeferEarly = true }
      .text("Buffer tagged vector effects from execution until their owning commit.")
    opt[String]("vector-defer-fault").validate(v => if(v.nonEmpty && vexiiriscv.test.VectorTraceBuffer.faults.contains(v)) success else failure("unknown vector report fault"))
      .action { (v, c) => vectorDeferFault = v }
      .text("Inject one vector report error: missing, duplicate, wrong-tag, late, before-defer, mem-missing, mem-late, mem-scalar, mem-reorder.")
    opt[Unit]("jtag-remote").unbounded().action { (v, c) => jtagRemote = true }
      .text("Enable remote JTAG; requires --debug-jtag-tap.")
    opt[Int]("memory-latency").action { (v, c) => dbusBaseLatency = v; ibusBaseLatency = v }
      .text("Set the base latency for both instruction and data memory accesses; default: 0.")
    FsmOption(parser, fsmTasksGen)
    opt[Int]("seed").action { (v, c) => seed = v }
      .text("Set the simulation random seed; default: 2.")
    opt[Unit]("rand-seed").action { (v, c) => seed = scala.util.Random.nextInt() }
      .text("Generate a random simulation seed.")

    opt[String]("spawn-process").unbounded().action { (v, c) => spawnProcess = Some(v) }
      .text("Start an external command and finish the simulation from its exit status.")
    checkConfig { _ => if(passPolicy == "all" && failPolicy == "all") failure("--pass-policy and --fail-policy cannot both be all") else success }
    checkConfig { _ =>
      if(vectorDeferFault.startsWith("mem-") && vectorDeferMemory < 0) failure("memory report faults require --vector-defer-memory")
      else if(vectorDeferFault.nonEmpty && !vectorDeferFault.startsWith("mem-") && !vectorDeferEarly) failure("arithmetic report faults require --vector-defer-early")
      else if(vectorDeferHold != 0 && vectorDeferMemory < 0) failure("--vector-defer-hold requires --vector-defer-memory")
      else if (powerGlSmokeCycles.nonEmpty && powerGlDir.isEmpty) failure("--power-gl-smoke-cycles requires --power-gl")
      else if (powerHarness && (vectorSystemTrace || vectorIrqInject || vectorDeferEarly || vectorPerfTrace))
        failure("--power-harness elaborates the core without the vector trace probes")
      else success
    }
  }

  def test(compiled : SimCompiled[TestBenchDut]): Unit = {
    dualSim match {
      case true => DualSimTracer.withCb(compiled, window = 200000 * 10, seed=seed)(test)
      case false => compiled.doSimUntilVoid(name = getTestName(), seed=seed) { dut => disableSimWave(); test(dut, f => f) }
    }
  }

  def test(duts : TestBenchDut, onTrace : (=> Unit) => Unit = cb => {}) : Unit = {
    val dut = duts.cores.head
    val fsmTasks =  mutable.Queue[FsmTask]()
    for(gen <- fsmTasksGen) fsmTasks += gen()
    val cd = dut.clockDomain.withSyncReset()
    var glSnapshot = 0L
    def snapshotGl(): Unit = if (powerGlDir.nonEmpty) {
      glSnapshot += 1
      duts.powerGlSnapshot #= glSnapshot
    }
    if (powerGlDir.nonEmpty) duts.powerGlSnapshot #= 0
    cd.forkStimulus(10)
    simSpeedPrinter.foreach(cd.forkSimSpeedPrinter)

    failAfter.foreach(delayed(_)(simFailure("Reached Timeout")))
    // Gate-level runs take hours: report the position every 100k cycles
    // (one wake-up per report, so no per-cycle JVM cost).
    if (powerGlDir.nonEmpty) fork {
      val period = 100000
      val start = System.nanoTime()
      var last = start
      var cycle = 0L
      while (true) {
        cd.waitSampling(period)
        cycle += period
        val now = System.nanoTime()
        println(f"POWER GL progress cycle=$cycle elapsed_s=${(now - start) * 1e-9}%.0f rate=${period / ((now - last) * 1e-9)}%.0f")
        last = now
      }
    }
    powerGlSmokeCycles.foreach { cycles =>
      // Take the final snapshot off the sampling edge and let it reach Verilator.
      delayed(cycles * 10 + 1) {
        snapshotGl()
        delayed(1) {
          println(s"POWER GL SMOKE PASS cycles=$cycles")
          simSuccess()
        }
      }
    }

//    fork{
//      while(true){
//        enableSimWave()
//        sleep(1000)
//        disableSimWave()
//        sleep(1000000)
//      }
//    }

    val xlen = dut.database(Riscv.XLEN)

    // Rvls will check that the CPUs are doing things right
    val rvls = withRvlsCheck generate new RvlsBackend(new File(currentTestPath()))
    if (withRvlsCheck) {
      rvls.spinalSimFlusher(10 * 10000)
      rvls.spinalSimTime(10000)
    }

    // Collect traces from the CPUs behavior
    val probes = duts.cores.zipWithIndex.map { case (dut, i) =>
      val konataBackend = traceKonata.option(new Backend(new File(currentTestPath(), s"konata$i.log")))
      delayed(1)(konataBackend.foreach(_.spinalSimFlusher(10 * 10000))) // Delayed to ensure this is registered last
      val probe = new VexiiRiscvProbe(dut, konataBackend, withRvls, duts.vectorReports.get(i))
      probe.vectorDeferReports = if(vectorDeferMemory >= 0 && vectorDeferReports < 0) 0 else vectorDeferReports
      probe.vectorDeferMemory = vectorDeferMemory
      probe.vectorDeferHold = vectorDeferHold
      require(vectorDeferMemory < 0 || duts.cores.size == 1 && probe.hartsCount == 1,
        "--vector-defer-memory requires one hart")
      require(vectorDeferMemory < 0 || probe.vectorMemoryEnabled, "--vector-defer-memory requires vector memory")
      probe.vectorDeferEarly = vectorDeferEarly
      probe.vectorDeferFault = vectorDeferFault
      require(!(probe.vectorQueue && vectorDeferEarly), "--vector-defer-early models a queue the RTL already has")
      if (withRvlsCheck) probe.add(rvls)
      probe.enabled = withProbe
      probe.trace = false
      val hartId = probe.hartsIds.head
      val host = dut.host[PrivilegedPlugin]

      cd.onSamplings {
        host.logic.rdtime #= probe.cycle
      }


      dut.host.get[LsuPlugin].filter(_.withLlcFlush).foreach { p =>
        val bus = p.logic.llcBus
        val rspQueue = StreamDriver.queue(bus.rsp, cd)

        StreamReadyRandomizer(bus.cmd, cd)
        StreamMonitor(bus.cmd, cd) { _ =>
          rspQueue._2.enqueue { _ => }
        }
      }

      val rfInit = hartRegisterValues.collect { case ((`hartId`, id), value) => id -> value }.toSeq
      if(rfInit.nonEmpty) {
        val rf = dut.host.find[RegFilePlugin](_.rfSpec == IntRegFile)
        fork {
          // TrapPlugin keeps this hart in RESET until the register-file initializer is done.
          cd.waitSampling()
          waitUntil(cd.resetSim.toBoolean == false)
          waitUntil(rf.logic.initalizer.done.toBoolean)
          rfInit.foreach { case (id, value) =>
            rf.simSetRegister(id, value)
            probe.backends.foreach(_.setRegister(hartId, id, value.toLong))
          }
        }
      }

      probe
    }

    // Things to enable when we want to collect traces
    val tracerFile = traceRvlsLog.option(new FileBackend(new File(currentTestPath(), "tracer.log")))
    onTrace {
      if (traceWave) enableSimWave()
      if (withRvlsCheck && traceSpikeLog) rvls.debug()
      if (traceKonata) probes.foreach(_.trace = true)

      tracerFile.foreach{f =>
        f.spinalSimFlusher(10 * 10000)
        f.spinalSimTime(10000)
        probes.foreach(_.add(f))
      }

      probes.foreach { probe =>
        val r = probe.backends.reverse
        probe.backends.clear()
        probe.backends ++= r
      }
    }
    val probe = probes.head
    def checkedSuccess(): Unit = {
      probes.foreach(_.finish())
      simSuccess()
    }
    passAfter.foreach(delayed(_)(checkedSuccess()))

    duts.cores.zip(probes).foreach { case (dut, dutProbe) =>
      val regions = dut.host.services.collectFirst {
        case p: LsuCachelessPlugin => p.regions.get
        case p: LsuL1Plugin => p.regions.get
      }.get
      val hartId = dutProbe.hartsIds.head

      for(region <- regions){
        dutProbe.backends.foreach { b =>
          val mapping = region.mapping match {
            case sm : SizeMapping => sm
          }
          if(mapping.base != 0x1000) {
            b.addRegion(hartId, region.isMain.mux(0, 1), mapping.base.toLong, mapping.size.toLong)
          }
        }
      }
    }


    val mem = SparseMemory(seed = 0)
    // Load the binaries
    for ((offset, file) <- bins) {
      mem.loadBin(offset, file)
      if (withRvlsCheck) rvls.loadBin(offset, file)
      tracerFile.foreach(_.loadBin(offset, file))
    }

    for ((offset, value) <- u32s) {
      mem.write(offset, value)
      val array = ByteBuffer.allocate(4).putInt(value).array.reverse
      if (withRvlsCheck) rvls.loadBytes(offset, array)
      tracerFile.foreach(_.loadBytes(offset, array))
    }

    // load elfs
    val loadedElfs = ArrayBuffer[Elf]()
    for (file <- elfs) {
      val elf = new Elf(file, xlen)
      loadedElfs += elf
      elf.load(mem, 0)
      if (withRvlsCheck) rvls.loadElf(0, elf.f)
      tracerFile.foreach(_.loadElf(0, elf.f))

      duts.cores.zip(probes).foreach { case (dut, dutProbe) =>
        val hartId = dutProbe.hartsIds.head
        if (powerHarness) hartStartSymbol.get(hartId).orElse(startSymbol).foreach { symbol =>
          val mask = if (xlen == 32) 0xFFFFFFFFl else -1l
          val pc = (elf.getSymbolAddress(symbol) + startSymbolOffset) & mask
          val reset = dut.host[vexiiriscv.fetch.PcPlugin].resetVector.toLong & mask
          if (pc != reset) {
            elf.foreachSection { section =>
              val h = section.header
              val lo = h.sh_addr & 0xFFFFFFFFl
              if ((h.sh_flags & net.fornwall.jelf.ElfSectionHeader.FLAG_ALLOC) != 0 && h.sh_size > 0 && lo < reset + 4 && reset < lo + h.sh_size)
                throw new Exception(f"--power-harness: an ELF section at 0x$lo%x covers the reset vector 0x$reset%x")
            }
            val off = pc - reset
            assert(off % 2 == 0 && off >= -(1l << 20) && off < (1l << 20), f"--power-harness: start 0x$pc%x out of JAL range of 0x$reset%x")
            val i = off.toInt
            val jal = (((i >> 20) & 1) << 31) | (((i >> 1) & 0x3ff) << 21) | (((i >> 11) & 1) << 20) | (((i >> 12) & 0xff) << 12) | 0x6f
            mem.write(reset, jal)
            val bytes = ByteBuffer.allocate(4).putInt(jal).array.reverse
            if (withRvlsCheck) rvls.loadBytes(reset, bytes)
            tracerFile.foreach(_.loadBytes(reset, bytes))
            println(f"power harness: hart $hartId boots at 0x$reset%x, jal 0x$jal%08x to 0x$pc%x")
          }
          dutProbe.backends.foreach(_.setPc(hartId, reset))
        }
        if (!powerHarness) hartStartSymbol.get(hartId).orElse(startSymbol).foreach { symbol => fork {
          val pc = elf.getSymbolAddress(symbol) + startSymbolOffset

          waitUntil(cd.resetSim.toBoolean == false); sleep(1)
          println(f"set hart $hartId pc to 0x$pc%x")
          dut.host[PcService].simSetPc(pc)
          dutProbe.backends.foreach(_.setPc(hartId, pc))
        }}
      }

    }

    if(loadedElfs.nonEmpty) {
      val hartIds = probes.flatMap(_.hartsIds).distinct.sorted
      def formatSymbol(pattern : String, hartId : Int) = String.format(Locale.ROOT, pattern, Int.box(hartId))
      def symbolNames(default : String, overrides : collection.Map[Int, String]) =
        hartIds.map(hartId => hartId -> overrides.getOrElse(hartId, formatSymbol(default, hartId))).toMap
      def symbolAddresses(names : collection.Map[Int, String]) = hartIds.map { hartId =>
        val addresses = loadedElfs.flatMap { elf =>
          Option(elf.getELFSymbol(names(hartId))).map(symbol => (xlen == 32).mux(symbol.st_value & 0xFFFFFFFFl, symbol.st_value))
        }.toSet
        hartId -> addresses
      }.toMap

      val passSymbols = symbolNames(passSymbolName, hartPassSymbolNames)
      val failSymbols = symbolNames(failSymbolName, hartFailSymbolNames)
      val passAddresses = symbolAddresses(passSymbols)
      val failAddresses = symbolAddresses(failSymbols)
      val states = mutable.Map(hartIds.map(_ -> 0).toList : _*)
      var terminalScheduled = false

      def passReached = passPolicy match {
        case "all" => hartIds.forall(states(_) == 1)
        case "any" => hartIds.exists(states(_) == 1)
      }
      def failReached = failPolicy match {
        case "all" => hartIds.forall(states(_) == -1)
        case "any" => hartIds.exists(states(_) == -1)
      }
      // Accepted vector instructions may still run at the pass symbol; their effects are checked once they complete
      def afterVectorDrain(body: => Unit, polls: Int = 0): Unit = {
        if(probes.forall(_.vectorIdle)) body
        else if(polls > 1000000) simFailure("the vector queue did not drain after the pass symbol")
        else delayed(10)(afterVectorDrain(body, polls + 1))
      }
      def scheduleTerminal(): Unit = {
        if(!terminalScheduled && (failReached || passReached)) {
          terminalScheduled = true
          delayed(1) {
            if(failReached) {
              val failed = hartIds.filter(states(_) == -1).map(hartId => s"$hartId=${failSymbols(hartId)}").mkString(", ")
              simFailure(s"Software reached the fail symbol on hart(s): $failed")
            } else if(passReached) {
              afterVectorDrain {
                snapshotGl()
                if (powerGlDir.nonEmpty) delayed(1)(checkedSuccess())
                else checkedSuccess()
              }
            }
          }
        }
      }

      val callback = { (hartId : Int, pc : Long) =>
        if(states(hartId) == 0) {
          if(failAddresses(hartId).contains(pc)) {
            states(hartId) = -1
            scheduleTerminal()
          } else if(passAddresses(hartId).contains(pc)) {
            states(hartId) = 1
            scheduleTerminal()
          }
        }
      }
      probes.foreach(_.commitsCallbacks += callback)
    }

    val hosts = duts.cores.map(_.host[PrivilegedPlugin])
    val privs = hosts.map(_.hart(0))
    val peripheral = new PeripheralEmulator(
      mei = if(hosts.head.p.withExternalInterrupt) privs.map(_.int.m.external) else Seq.empty,
      sei = if(hosts.head.p.withSupervisor && hosts.head.p.withExternalInterrupt) privs.map(_.int.s.external) else Seq.empty,
      msi = privs.map(_.int.m.software),
      mti = privs.map(_.int.m.timer),
      cd = cd
    ){
      override def getClintTime(): BigInt = probe.cycle
      cmb.mem = mem
    }
    peripheral.withStdIn = withStdIn
    if(vectorIrqInject) {
      require(vectorSystemTrace, "interrupt injection requires the system trace")
      val names = Seq("irq_div_timer", "irq_add_timer", "irq_div_software", "irq_add_software", "irq_load_timer", "irq_ff_timer", "irq_compress_timer")
      val sites = loadedElfs.flatMap(elf => names.flatMap(n =>
        Option(elf.getELFSymbol(n)).map(s => ((if(xlen == 32) s.st_value & 0xffffffffL else s.st_value), n))
      )).toMap
      require(sites.nonEmpty, "no labelled vector interrupt sites")
      val seen = mutable.Set[Long]()
      val v = duts.vectorSystem.get.head.get
      var scheduled = Option.empty[(Long, String)]
      cd.onSamplings {
        scheduled.filter(_._1 <= probe.cycle).foreach { case (_, name) =>
          if(name.endsWith("software")) peripheral.access(true, peripheral.CLINT_BASE, Array[Byte](1, 0, 0, 0))
          else peripheral.cmp(0) = probe.cycle
          scheduled = None
        }
        // Inject during execution, after any speculative range proof.
        if(v.dataValid.toBoolean) {
          val pc = v.pc.toBigInt.longValue
          sites.get(pc).filter(_ => !seen(pc)).foreach { name =>
            seen += pc
            scheduled = Some((probe.cycle + 1, name))
          }
        }
      }
    }

    if(vectorSystemTrace) duts.cores.zipWithIndex.foreach { case (core, i) =>
      val v = duts.vectorSystem.get(i).get
      val wb = core.host[WhiteboxerPlugin].logic
      val out = new PrintWriter(new File(currentTestPath(), s"vector-system$i.csv"))
      out.println("cycle,event,pc,a,b,c")
      var previous = ""
      var previousDebug = ""
      cd.onSamplings {
        val pins = s"${v.enabled.toBoolean},${v.timerEnabled.toBoolean},${v.softwareEnabled.toBoolean},${v.resume.toBoolean},${v.armed.toBoolean},${v.trim.toBoolean}"
        if(pins != previous) {
          out.println(s"${probe.cycle},state,0,$pins")
          previous = pins
        }
        val debug = s"${v.haltRequest.toBoolean},${v.debugMode.toBoolean},${v.vstart.toInt}"
        if(debug != previousDebug) {
          out.println(s"${probe.cycle},debug,0,$debug")
          previousDebug = debug
        }
        if(v.valid.toBoolean) out.println(s"${probe.cycle},execute,${v.pc.toBigInt.toString(16)},${v.mem.toBoolean},${v.vs.toInt},${v.vstart.toInt}")
        if(v.rsp.valid.toBoolean) out.println(s"${probe.cycle},memory,0,${v.index.toInt},${v.rsp.trap.valid.toBoolean},${v.rsp.trap.code.toInt},${v.rsp.load.toBoolean},${v.rsp.access.toBoolean}")
        wb.commits.ports.foreach { p => if(p.valid.toBoolean) out.println(s"${probe.cycle},commit,${p.pc.toLong.toHexString},0,0,0") }
        if(wb.trap.ports.head.valid.toBoolean) out.println(s"${probe.cycle},trap,${v.epc.toBigInt.toString(16)},${wb.trap.ports.head.interrupt.toBoolean},${wb.trap.ports.head.cause.toInt},${v.vstart.toInt}")
        out.flush()
      }
      onSimEnd { out.close() }
    }


    if(vectorPerfTrace) duts.cores.indices.foreach { i =>
      val v = duts.vectorPerformance.get(i).get
      val out = new PrintWriter(new File(currentTestPath(), s"vector-perf$i.csv"))
      out.println("cycle,event,pc,tag,value")
      var previous = -1
      // Keep the same edge counter as the pipeline trace.
      def event(name: String, tag: Int = -1, value: BigInt = 0): Unit =
        out.println(s"${probes(i).cycle},$name,${v.pc.toBigInt.toString(16)},$tag,$value")
      cd.onSamplings {
        val state = v.state.toInt
        if(state != previous) { event("state", value = BigInt(state)); previous = state }
        if(v.complete.toBoolean) event("complete", v.completeTag.toInt)
        if(v.accept.toBoolean) event("accept", v.acceptTag.toInt, v.instruction.toBigInt)
        if(v.start.toBoolean) event("start", v.startTag.toInt, BigInt(v.startElement.toBoolean.toInt))
        if(v.issue.toBoolean) event("issue", v.issueTag.toInt, BigInt(v.issueLast.toBoolean.toInt))
        if(v.rawWait.toBoolean) event("raw_wait", v.issueTag.toInt)
        if(v.write.toBoolean) event("write", v.writeTag.toInt)
        if(v.progress.toBoolean) event("progress", v.progressTag.toInt)
        if(v.compressIssue.toBoolean) event("compress_issue", v.issueTag.toInt, BigInt(v.issueLast.toBoolean.toInt))
        if(v.reserve.toBoolean) event("compress_reserve", v.issueTag.toInt)
        if(v.x2.toBoolean) event("x2", v.x2Tag.toInt, BigInt(v.x2Last.toBoolean.toInt))
        if(v.flush.toBoolean) event("compress_flush", v.flushTag.toInt)
        if(v.flushWrite.toBoolean) event("compress_flush_write", v.writeTag.toInt)
        if(v.syncStart.toBoolean) event("sync_start")
        if(v.syncDone.toBoolean) event("sync_done")
        if(v.config.toBoolean) event("config")
        if(v.memoryStart.toBoolean) event("memory_start")
        if(v.memoryWrite.toBoolean) event("memory_write")
        if(v.memoryStore.toBoolean) event("memory_store")
        if(v.memoryConflict.toBoolean) event("memory_conflict")
        if(v.drained.toBoolean) event("reads_drained", v.drainedTag.toInt)
        if(v.checkCandidate.toBoolean) event("check_candidate", value = BigInt(v.checkFreeze.toBoolean.toInt | (v.checkRsWait.toBoolean.toInt << 1) | (v.checkStateWait.toBoolean.toInt << 2)))
        if(v.checkDispatch.toBoolean) event("check_dispatch")
        if(v.checkIssue.toBoolean) event("check_issue")
        if(v.checkWait.toBoolean) event("check_wait")
        if(v.checkResponse.toBoolean) event("check_response", value = BigInt(v.checkRedo.toBoolean.toInt | (v.checkSlow.toBoolean.toInt << 1)))
        if(v.engineCommit.toBoolean) event("engine_commit", v.engineCommitSlot.toInt, v.engineCount.toInt)
        if(v.engineFull.toBoolean) event("engine_full")
        if(v.engineRequest.toBoolean && !v.engineFire.toBoolean) event("engine_lost", value = BigInt(v.engineHeld.toBoolean.toInt))
        if(v.engineFire.toBoolean) event("engine_issue")
        // value bits: 0 store, 1 consumed, 2 store-buffer hit, 3 ok
        if(v.engineResult.toBoolean) event("engine_result", value = v.engineResultBits.toBigInt)
        if(v.engineStale.toBoolean) event("engine_stale")
        if(v.engineWrite.toBoolean) event("engine_write")
        if(v.engineWriteWait.toBoolean) event("engine_write_wait")
        if(v.engineDone.toBoolean) event("engine_done", v.engineDoneSlot.toInt)
        // value bits: 0 register conflict, 1 older store-buffer entries
        if(v.engineFormWait.toBoolean) event("engine_form_wait", value = v.engineFormBits.toBigInt)
        if(v.engineFormStall.toBoolean) event("engine_form_stall")
        if(v.engineHold.toBoolean) event("engine_hold")
        if(v.engineCredit.toBoolean) event("engine_credit")
        for (id <- v.dispatchIds) if (v.dispatchWait(id).toBoolean) event("dispatch_wait", id, v.dispatchBits(id).toBigInt)
      }
      onSimEnd { out.close() }
    }
    if (powerGlDir.nonEmpty) peripheral.powerMarkerListeners += { _ => snapshotGl() }

    // Per-segment SAIF: segment 0 is wave.saif from t=0 to the first marker;
    // segment k starts at the k-th marker write. Times are sim time (10 per cycle).
    if (powerSaif) {
      val dir = currentTestPath()
      val tsv = new java.io.PrintWriter(new File(dir, "segments.tsv"))
      tsv.println("seg\tfile\tmarker\tsim_time\tcycle")
      tsv.println("0\twave.saif\tstart\t0\t0")
      tsv.flush()
      onSimEnd { tsv.close() }
      val raw = spinal.sim.SimManagerContext.current.manager.raw
      val switchWave = raw.getClass.getMethod("switchWave", classOf[String])
      var seg = 0
      peripheral.powerMarkerListeners += { v =>
        seg += 1
        val name = f"seg$seg%06d.saif"
        switchWave.invoke(raw, new File(dir, name).getAbsolutePath)
        val t = simTime()
        tsv.println(f"$seg\t$name\t0x$v%08x\t$t\t${t / 10}")
        tsv.flush()
      }
    }

    val manager = IoDeviceManager()

    // A RAM-backed IO window at 0x10020000, beyond the CLINT register range.
    manager.registerDevice(SizeMapping(0x10020000L, 0x2000L), new EmulatedDevice {
      override def access(write: Boolean, address: BigInt, data: Array[Byte]): Boolean = {
        if(write) {
          for(i <- data.indices) mem.write(0x10020000L + address.toLong + i, data(i))
        } else mem.readBytes(0x10020000L + address.toLong, data.length, data, 0)
        false
      }
    })
    manager.registerDevice(SizeMapping(0x10000000L, 0x10000000L), peripheral)

    val imsics = duts.cores.map{ v =>
      val priv = v.host[PrivilegedPlugin]
      val imsic = v.host.get[ImsicPlugin]
      (priv, imsic)
    }.filter{ case (priv, imsic) => priv.p.withImsic && imsic.nonEmpty }.map { case (priv, imsic) => (imsic.get.logic.harts.head, priv.hartIds.head)}

    if (imsics.nonEmpty) {
      val mLayout = ImsicPeripheralEmulator.machineLayout
      val mInfo = imsics.map{ case (imsic, hartId) =>
        val file = imsic.m
        file.file.asImsicFileInfo().copy(hartId = hartId, groupHartId = hartId) -> file.trigger
      }
      val mImsic = ImsicPeripheralEmulator.build(
        base      = mLayout.base,
        mapping   = mLayout.mapping,
        bindings  = mInfo.toSeq,
        cd        = cd
      )
      mImsic.foreach(device => manager.registerDevice(device.addressMapping, device))

      val sLayout = ImsicPeripheralEmulator.supervisorLayout
      val sInfo = imsics.flatMap { case (imsic, hartId) =>
        val infos = mutable.ArrayBuffer[(ImsicFileInfo, Stream[UInt])]()

        val sFile = imsic.s
        if (sFile != null) infos += sFile.file.asImsicFileInfo().copy(hartId = hartId, groupHartId = hartId) -> sFile.trigger

        val vsFiles = imsic.vs
        if (vsFiles != null) infos ++= vsFiles.files.zip(vsFiles.triggers).map { case (file, trigger) => file.asImsicFileInfo().copy(hartId = hartId, groupHartId = hartId) -> trigger }

        infos
      }

      if (sInfo.nonEmpty) {
        val sImsic = ImsicPeripheralEmulator.build(
          base      = sLayout.base,
          mapping   = sLayout.mapping,
          bindings  = sInfo.toSeq,
          cd        = cd
        )
        sImsic.foreach(device => manager.registerDevice(device.addressMapping, device))
      }
    }

    var forceProbe = Option.empty[Long => Unit]

    def mapFetchAxi4(axi : Axi4ReadOnly): Unit = {
      val agent = new Axi4ReadOnlySlaveAgent(axi.ar, axi.r, cd, withReadInterleaveInBurst = false) {
        arDriver.setFactor(ibusReadyFactor)
        rDriver.setFactor(ibusReadyFactor)

        override def readByte(address: BigInt, id : Int): Byte = {
          val addressLong = address.toLong
          axi.r.resp #= (addressLong < 0x20000000).mux(3, 0)
          mem.read(addressLong)
        }
      }
      agent.arDriver.setFactor(ibusReadyFactor)
      agent.rDriver.setFactor(ibusReadyFactor)
    }

    val fetchCachelessAxi4 = dut.host.get[fetch.FetchCachelessAxi4Plugin].map { p =>
      mapFetchAxi4(p.logic.bridge.axi)
    }
    val fetchCachedAxi4 = dut.host.get[fetch.FetchL1Axi4Plugin].map { p =>
      mapFetchAxi4(p.logic.axi)
    }

    def mapFetchWishbone(bus : Wishbone): Unit = {
      val addressShift = log2Up(bus.config.dataWidth/8)
      cd.onSamplings{
        delayed(1) {
          if (simRandom.nextFloat() < ibusReadyFactor && bus.CYC.toBoolean && bus.STB.toBoolean) {
            val addr = bus.ADR.toLong << addressShift
            val bytes = mem.readBytes(addr, bus.config.dataWidth / 8)
            val data = BigInt(1, bytes.reverse)
            bus.DAT_MISO #= data
            bus.ERR #= addr < 0x20000000
            bus.ACK #= true
          } else {
            bus.ACK #= false
            bus.ERR #= false
          }
        }
      }
    }

    val fetchCachelessWishbone = dut.host.get[fetch.FetchCachelessWishbonePlugin].map { p =>
      mapFetchWishbone(p.logic.bridge.bus)
    }
    val fetchCachedWishbone = dut.host.get[fetch.FetchL1WishbonePlugin].map { p =>
      mapFetchWishbone(p.logic.bus)
    }

    val fetchCachelessNative = duts.cores.flatMap(_.host.get[fetch.FetchCachelessPlugin].filter(!_.logic.bus.cmd.valid.isDirectionLess).map { p =>
      val bus = p.logic.bus
      val cmdReady = StreamReadyRandomizer(bus.cmd, cd)

      case class Cmd(address : Long, id : Int)
      val pending = mutable.ArrayBuffer[Cmd]()

      val cmdMonitor = StreamMonitor(bus.cmd, cd) { p =>
        pending += Cmd(p.address.toLong, p.id.toInt)
      }
      val rspDriver = FlowDriver(bus.rsp, cd) { p =>
        val doIt = pending.nonEmpty
        if (doIt) {
          val cmd = pending.randomPop()
          p.word #= mem.readBytes(cmd.address, p.p.dataWidth / 8)
          p.id #= cmd.id
          p.error #= cmd.address < 0x20000000
        }
        doIt
      }

      cmdReady.setFactor(ibusReadyFactor)
      rspDriver.setFactor(ibusReadyFactor)
    })

    val fetchCachedNative = duts.cores.flatMap(_.host.get[fetch.FetchL1Plugin].filter(!_.logic.bus.cmd.valid.isDirectionLess).map { p =>
      val bus = p.logic.bus
      val cmdReady = StreamReadyRandomizer(bus.cmd, cd)

      case class Rsp(data: Array[Byte], error : Boolean, id : Int)
      val pending = mutable.Queue[Rsp]()

      val cmdMonitor = StreamMonitor(bus.cmd, cd) { pay =>
        val address = pay.address.toLong
        val id = pay.id.toInt
        def doIt() = delayed(ibusBaseLatency*10) {
          for (i <- 0 until p.logic.memWordPerLine) {
            pending += Rsp(mem.readBytes(address + i * p.logic.bytePerMemWord, p.memDataWidth / 8), address < 0x10000000, id)
          }
        }

        forceProbe match {
          case Some(probe) => fork{
            probe(address)
            doIt()
          }
          case None => doIt()
        }
      }
      val rspDriver = StreamDriver(bus.rsp, cd) { p =>
        val doIt = pending.nonEmpty
        if (doIt) {
          val rsp = pending.dequeue()
          p.data #= rsp.data
          p.error #= rsp.error
          p.id #= rsp.id
        }
        doIt
      }

      cmdReady.setFactor(ibusReadyFactor)
      rspDriver.setFactor(ibusReadyFactor)
    })



    def doRead(address : Long, bytes : Int, dst : Array[Byte], offset : Int, io : Boolean): Boolean = {
      if (io) {
        val data = new Array[Byte](bytes)
        val error = manager.access(false, address, data)
        Array.copy(data, 0, dst, offset, bytes)
        error
      } else {
        mem.readBytes(address, bytes, dst, offset)
        false
      }
    }

    def doWrite(address : Long, src : Array[Byte], io : Boolean): Boolean = {
      if (io) {
        manager.access(true, address, src)
      } else {
        mem.write(address, src)
        false
      }
    }

    val lsuCachelessAxi = dut.host.get[LsuCachelessAxi4Plugin].map { p =>
      val axi = p.logic.axi
      val readAgent = new Axi4ReadOnlySlaveAgent(axi, cd, withReadInterleaveInBurst = false, withArReordering = true){
        arDriver.setFactor(dbusReadyFactor)
        rDriver.setFactor(dbusReadyFactor)
        val addresses = Array.fill(64)(0l)
        var bytes = Array.fill(64)(Array.fill(axi.config.dataWidth / 8)(0.toByte))
        override def readByte(address: BigInt, id : Int) : Byte = {
          val offset = (address-addresses(id)).toInt
          if(offset < 0) return simRandom.nextInt().toByte
          bytes(id) (offset)
        }

        override def onReadStart(address: BigInt, size: Int, length: Int, cache : Int, id : Int) = {
          assert(length == 0)
          doRead(address.toLong, 1 << size, bytes(id) , 0, cache == 0)
          addresses(id) = address.toLong
        }
      }
      val writeMonitor = new Axi4WriteOnlyMonitor(axi, cd){
        val addresses = Array.fill(64)(0l)
        val caches = Array.fill(64)(0l)
        var bytes = Array.fill[Array[Byte]](64)(null)
        override def onWriteStart(address: BigInt, id: Int, size: Int, len: Int, burst: Int, cache : Int) = {
          addresses(id) = address.toLong
          caches(id) = cache.toLong
          bytes(id) = Array.fill(1 << size)(0.toByte)
        }
        override def onWriteByte(address: BigInt, data: Byte, id: Int) = {
          bytes(id)(address-addresses(id) toInt) = data
        }
        override def onWriteLast(id : Int) = {
          doWrite(addresses(id), bytes(id), caches(id) == 0)
        }
      }
      val writeAgent = new Axi4WriteOnlySlaveAgent(axi, cd){
        awDriver.setFactor(dbusReadyFactor)
        wDriver.setFactor(dbusReadyFactor)
        bDriver.setFactor(dbusReadyFactor)
      }
    }

    val lsuCachelessWishbone = dut.host.get[LsuCachelessWishbonePlugin].map { p =>
      val bus = p.logic.wishbone
      val addressShift = log2Up(bus.config.dataWidth / 8)
      cd.onSamplings {
        delayed(1) {
          if (simRandom.nextFloat() < ibusReadyFactor && bus.CYC.toBoolean) {
            val mask = bus.SEL.toInt
            val byteOffset = Integer.numberOfTrailingZeros(mask)
            val size = Integer.numberOfTrailingZeros((~mask) >> byteOffset)
            val addr = (bus.ADR.toLong << addressShift) + byteOffset
            val io = manager.hit(addr)
            val error = if(bus.WE.toBoolean) {
              val bytes = bus.DAT_MOSI.toBytes.drop(byteOffset).take(size)
              doWrite(addr, bytes, io)
            } else {
              val bytes = new Array[Byte](bus.config.dataWidth/8)
              val error = doRead(addr, size, bytes, byteOffset, io)
              val data = BigInt(1, bytes.reverse)
              bus.DAT_MISO #= data
              error
            }
            bus.ERR #= error || addr < 0x10000000
            bus.ACK #= true
          } else {
            bus.ACK #= false
            bus.ERR #= false
          }
        }
      }
    }


    val lrResv = mutable.HashMap[(Int, Int), (Long, Int)]()

    val lsuCachelessNative = duts.cores.zipWithIndex.flatMap { case (dut, hartId) =>
      dut.host.get[execute.lsu.LsuCachelessBusProvider].filter(!_.getLsuCachelessBus().cmd.valid.isDirectionLess).map((_, hartId))
    }.map { case (p, hartId) =>
      val bus = p.getLsuCachelessBus()
      val cmdReady = StreamReadyRandomizer(bus.cmd, cd)
      bus.cmd.ready #= true

      case class Access(
       id : Int,
       write : Boolean,
       address: Long,
       data : Array[Byte],
       bytes : Int,
       io : Boolean,
       hartId : Int,
       uopId : Int,
       amoEnable : Boolean,
       amoOp : Int
     )
      val pending = mutable.Queue[Access]()

      val cmdMonitor = StreamMonitor(bus.cmd, cd) { p =>
        val bytes = 1 << bus.cmd.size.toInt
        val address = p.address.toLong
        val offset = address.toInt & (bytes-1)
        pending.enqueue(
          Access(
            p.id.toInt,
            p.write.toBoolean,
            address,
            p.data.toBytes.drop(offset).take(bytes),
            bytes,
            p.io.toBoolean,
            p.hartId.toInt,
            p.uopId.toInt,
            if(p.amoEnable != null) p.amoEnable.toBoolean else false,
            if(p.amoOp != null) p.amoOp.toInt else 0
          )
        )
      }
      val rspDriver = FlowDriver(bus.rsp, cd) { p =>
        val doIt = pending.nonEmpty
        if (doIt) {
          val cmd = pending.dequeue()
          val hart = (hartId, cmd.hartId)

          def read(dst : Array[Byte], offset : Int): Boolean = {
            assert(!(cmd.amoEnable && cmd.io), "io amo not supported in testbench yet")
            doRead(cmd.address, cmd.bytes, dst, offset, cmd.io)
          }
          def write(): Boolean = {
            assert(!(cmd.amoEnable && cmd.io), "io amo not supported in testbench yet")
            val error = doWrite(cmd.address, cmd.data, cmd.io)
            if (!error) lrResv.keys.filter { hart =>
              val (reservedAddress, reservedBytes) = lrResv(hart)
              cmd.address < reservedAddress + reservedBytes && reservedAddress < cmd.address + cmd.bytes
            }.toList.foreach(hart => lrResv.remove(hart))
            error
          }

          val bytes = new Array[Byte](p.p.dataWidth / 8)
          var error = false
          var scMiss = simRandom.nextBoolean()
          simRandom.nextBytes(bytes)
          if (cmd.address < 0x10000000) {
            error = true
            if (cmd.amoEnable) {
              import vexiiriscv.execute.lsu.LsuCachelessBusAmo._
              if (cmd.amoOp != LR) lrResv.remove(hart)
            } else if (cmd.write) {
              lrResv.remove(hart)
            }
          } else if (!cmd.amoEnable) {
            if (cmd.write) {
              error = write()
            } else {
              error = read(bytes, cmd.address.toInt & (p.p.dataWidth / 8 - 1))
            }
          } else {
            import vexiiriscv.execute.lsu.LsuCachelessBusAmo._
            cmd.amoOp match {
              case LR => {
                lrResv.remove(hart)
                error = read(bytes, cmd.address.toInt & (p.p.dataWidth / 8 - 1))
                if(!error) lrResv(hart) = (cmd.address, cmd.bytes)
              }
              case SC => {
                val hit = lrResv.remove(hart).contains((cmd.address, cmd.bytes))
                if (hit) error = write()
                scMiss = !hit
              }
              case amoOp => {
                def bytesToLong(a : Array[Byte]) = a.zipWithIndex.map{case (v, i) => (v.toLong & 0xFFl) << i*8}.reduce(_ | _) << cmd.bytes*8 >> cmd.bytes*8
                val memBytes = new Array[Byte](cmd.bytes); error = read(memBytes, 0)

                if(!error){
                  val memWrite = VexiiRiscvProbe.amoWriteValue(amoOp, cmd.bytes, bytesToLong(cmd.data), bytesToLong(memBytes))
                  Array.copy(memBytes, 0, bytes, cmd.address.toInt & (p.p.dataWidth / 8 - 1), cmd.bytes)
                  for(i <- 0 until cmd.bytes) cmd.data(i) = (memWrite >> i*8).toByte
                  error = write()
                }
              }
            }
          }
          p.data #= bytes
          p.error #= error
          p.id #= cmd.id
          if(p.scMiss != null) p.scMiss #= scMiss
        }
        doIt
      }

      cmdReady.setFactor(dbusReadyFactor)
      rspDriver.setFactor(dbusReadyFactor)
    }


    val lsuCachedAxi = dut.host.get[LsuL1Axi4Plugin].map { p =>
      val axi = p.logic.axi

      val readAgent = new Axi4ReadOnlySlaveAgent(axi, cd, withReadInterleaveInBurst = false, withArReordering = true){
        arDriver.setFactor(dbusReadyFactor)
        rDriver.setFactor(dbusReadyFactor)
        override def readByte(address: BigInt, id : Int) : Byte = {
          mem.readByteAsInt(address.toLong).toByte
        }
      }
      val writeMonitor = new Axi4WriteOnlyMonitor(axi, cd){
        override def onWriteByte(address: BigInt, data: Byte, id: Int) = {
          mem.write(address.toLong, data)
        }
      }
      val writeAgent = new Axi4WriteOnlySlaveAgent(axi, cd){
        awDriver.setFactor(dbusReadyFactor)
        wDriver.setFactor(dbusReadyFactor)
        bDriver.setFactor(dbusReadyFactor)
      }
    }
    val lsuCacheedWishbone = dut.host.get[LsuL1WishbonePlugin].map { p =>
      val bus = p.logic.bus
      val addressShift = log2Up(bus.config.dataWidth / 8)
      cd.onSamplings {
        delayed(1) {
          if (simRandom.nextFloat() < ibusReadyFactor && bus.CYC.toBoolean) {
            val mask = bus.SEL.toInt
            val addr = (bus.ADR.toLong << addressShift)
            if(bus.WE.toBoolean){
              val bytes = bus.DAT_MOSI.toBytes
              mem.write(addr, bytes)
            } else {
              val bytes = mem.readBytes(addr, bus.config.dataWidth/8)
              val data = BigInt(1, bytes.reverse)
              bus.DAT_MISO #= data
            }
            bus.ERR #= addr < 0x10000000
            bus.ACK #= true
          } else {
            bus.ACK #= false
            bus.ERR #= false
          }
        }
      }
    }

    val lsul1 = duts.lsuL1TlBus.get map (bus => new Area{
      val tlLog = lsuTlLog.map(f => new PrintWriter(new File(f)))
      tlLog.foreach(w => onSimEnd(w.close()))
      val ma = new MemoryAgent(bus, cd, seed = 0, randomProberFactor = if(dbusReadyFactor < 1.0) 0.2f else 0.0f, memArg = Some(mem))(null) {
        driver.driver.setFactor(dbusReadyFactor)
        val checker = if (monitor.bus.p.withBCE) Checker(monitor)
        override def checkAddress(address: Long) = address >= 0x20000000 || address >= 0x1000 && address < 0x2000
        override def delayOnA(a: TransactionA) = {
          tlLog.foreach { w =>
            val data = if (a.data == null) "-" else a.data.map(b => f"${b & 0xff}%02x").mkString
            w.println(f"${simTime() / 10}%d ${a.opcode} ${a.source}%d ${a.address.toLong}%08x ${a.size}%d $data")
          }
//          if(a.address == 0x81820000l){
//            println(f"miaou ${mem.readByteAsInt(0x817FFFF3l)}%x")
//            println(s"\n!! $simTime ${a.opcode.getName} ${a.data}")
//          }
          if(dbusBaseLatency != 0) cd.waitSampling(dbusBaseLatency)
          if(dbusReadyFactor < 1.0) super.delayOnA(a)
        }
        forceProbe = Some { address =>
          this.reserve(address)
          this.handleCoherency(
            address = address,
            isAquire = false,
            sourceAgent = null,
            cap = 2,
            allowProbePerm = false
          )
          this.release(address)
        }
      }
    })

    val hal = new FsmHal {
      override def next(): Unit = {
        if (fsmTasks.nonEmpty) fsmTasks.dequeue()
        if (fsmTasks.nonEmpty) fsmTasks.head.start(this)
      }
      override def putc(value: String): Unit = peripheral.getcQueue ++= value.map(_.toByte)
    }
    if (fsmTasks.nonEmpty) fsmTasks.head.start(hal)
    peripheral.putcListeners += (c => if (fsmTasks.nonEmpty) fsmTasks.head.getc(hal, c))

    dut.host.services.foreach {
      case p : EmbeddedRiscvJtag => {
        p.debugCd.resetSim #= true
        delayed(20) (p.debugCd.resetSim #= false)
        if (jtagRemote) {
          assert(p.logic.jtag != null, "--jtag-remote needs the embedded JTAG TAP (--debug-jtag-tap)")
          CheckSocketPort.reserve(JtagRemote.defaultPort)
          onSimEnd(CheckSocketPort.release(JtagRemote.defaultPort))
          while (!CheckSocketPort(JtagRemote.defaultPort)) {
            Thread.sleep(100)
          }
          JtagRemote(p.logic.jtag, 20)
          probe.checkLiveness = false
        }
      }
      case _ =>
    }

    val cfu = duts.cores.map { dut =>
      dut.host.get[CfuPlugin] map (p => new Area{
        val bus = p.logic.bus
        var maxPending = 3
        val rspQueue = mutable.Queue[CfuRsp => Unit]()
        val cmdMonitor = StreamMonitor(bus.cmd, cd){ i =>
          val result = (i.inputs(0).toLong + i.inputs(1).toLong + i.function_id.toLong) & 0xFFFFFFFFl
          val id = i.request_id.toInt
          rspQueue += { o =>
            o.outputs(0) #= result
            o.response_id #= id
            o.status #= 0
            if(simRandom.nextInt(100) < 10){
              maxPending = simRandom.nextInt(5)+1
            }
          }
        }
        val rspDriver = StreamDriver(bus.rsp, cd) { p =>
          if(rspQueue.isEmpty) false else {
            rspQueue.dequeue().apply(p)
            true
          }
        }
        var readyOk = true
        cd.onSamplings{
          readyOk = simRandom.nextBoolean()
//        rspDriver.setFactor(1.0f)
        }
        var ready = bus.cmd.ready.toBoolean
        sim.forkSensitive {
          val readyNew = readyOk && rspQueue.size - bus.rsp.ready.toInt < maxPending
          if(readyNew != ready) {
            bus.cmd.ready #= readyNew
            ready = readyNew
          }
        }
      })
    }

    spawnProcess.foreach{ v =>
      delayed(10000){
        val p = DoCmd.startCmd(v)
        onSimEnd(if(p.isAlive())p.destroy())
        periodicaly(10*1000) {
          if (!p.isAlive()) {
            p.exitValue() match {
              case 0 => checkedSuccess()
              case _ => simFailure()
            }
          }
        }
      }
    }

    if(printStats) onSimEnd {
      probes.foreach(probe => println(probe.getStats()))
    }
  }
}
