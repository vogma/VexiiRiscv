package vexiiriscv.misc

import spinal.core._
import spinal.lib._
import spinal.lib.misc.plugin.FiberPlugin
import vexiiriscv.Global
import vexiiriscv.Global.COMMIT
import vexiiriscv.decode.Decode
import vexiiriscv.execute.{ExecuteLaneService, ExecutePipelinePlugin}
import vexiiriscv.execute.vector.VectorPlugin
import vexiiriscv.schedule.DispatchPlugin

import scala.collection.mutable.ArrayBuffer

/**
 * Registered copies of commit, dispatch and vector state for an FPGA logic analyzer, marked mark_debug.
 * idle counts the cycles since the last commit outside WFI; data packs the other fields (layout printed at elaboration).
 */
class HangProbePlugin extends FiberPlugin {
  val logic = during setup new Area {
    val pbp = host[PipelineBuilderPlugin]
    val buildBefore = retains(pbp.elaborationLock)
    awaitBuild()

    val fields = ArrayBuffer[(String, Bits)]()
    def add(name: String, that: Data): Unit = fields += name -> that.asBits

    val tp = host[TrapPlugin]
    val ctrls = host.list[ExecuteLaneService].map(_.execute(tp.trapAt))
    val commits = ctrls.map(c => c.down.isFiring && c.down(COMMIT))
    val wfi = tp.logic.harts(0).trap.fsm.wfi
    add("commits", commits.asBits)
    add("commitPc", ctrls.reader(commits)(c => Global.expendPc(c(Global.PC), 64)).resize(32))
    add("wfi", wfi)
    add("trapBusy", tp.api.harts(0).fsmBusy)
    add("holdPrivChange", tp.api.harts(0).holdPrivChange)
    add("executeFreeze", host[ExecutePipelinePlugin].isFreezed())

    val dp = host[DispatchPlugin]
    val dpl = dp.logic
    for (id <- 0 until 2) {
      val c = dpl.candidates(id)
      val a = dpl.scheduler.arbiters(id)
      add(s"cand${id}Valid", c.ctx.valid)
      add(s"cand${id}Fire", c.fire)
      // 0 sources, 1 reservation, 2 flush, 3 fence, 4 candidate hazard, 5 halt, 6 no lane, 7 hart taken
      add(s"cand${id}Wait", (!dpl.scheduler.hartFree(id)(0)) ## !a.layerOh.orR ## dp.api.haltDispatch ## a.candHazard ##
        c.fenceOlderHazards ## c.flushHazards ## c.reservationHazards.orR ## c.rsHazards.orR)
      add(s"cand${id}Uop", c.ctx.uop)
    }

    val vector = host.get[VectorPlugin].filter(p => p.queueDepth > 0 && p.withMemory).map(p => new Area {
      val v = p.logic
      val q = v.e0.queue.q
      add("e0Pc", Global.expendPc(v.e0(Global.PC), 64).resize(32))
      add("e0Valid", v.e0.isValid)
      add("e0Sel", v.e0.sel)
      add("e0Ready", v.e0.isReady)
      add("e0Queued", v.e0.queue.queued)
      add("laneFreeze", v.elp.isFreezed())
      add("qCount", q.count)
      add("qExecuting", q.executing)
      add("qFull", q.full)
      add("qPop", q.pop)
      add("qRunning", q.running)
      add("qIdle", q.idle)
      add("qPush", q.push.valid)
      add("qDone", q.done)
      add("seqValid", v.memory.seq.valid)
      add("seqFire", v.memory.seq.fire)
      add("seqFirst", v.memory.seq.first)
      add("vcsHalted", v.vcs.accessHalted)
      add("unitBusy", v.arithmetic.io.busy ## v.element.io.busy)
      if (p.memoryCheck) {
        add("checkSending", v.memory.check.sending)
        add("checkPending", v.memory.check.statePending)
        add("checkIssued", v.memory.check.issued)
        add("checkPassed", v.memory.check.passed)
        add("portRsp", v.memory.port.rsp.valid ## v.memory.port.rsp.check.enable ## v.memory.port.rsp.trap.valid)
      }
      if (p.memoryDecoupled) {
        val e = v.engine
        add("qEngineHazard", q.engine.hazard)
        add("tagsLive", q.tags.live)
        add("tagsCompleted", q.tags.completed)
        add("engineLive", e.live)
        add("engineDone", e.completion.done)
        add("engineBusy", e.slots.busy)
        add("engineCount", e.slots.count)
        add("engineFull", e.slots.full)
        add("engineCommit", e.commit.valid)
        add("engineLsu", e.lsu.cmd.valid ## e.lsu.cmd.ready ## e.lsuHeld ## e.lsu.rsp.valid ## e.lsu.accept)
        add("engineResult", e.result.take ## e.result.error)
        add("engineWrite", e.write.valid ## e.writeFree ## (e.loads.count =/= 0))
        add("engineForm", e.former.active ## e.former.started ## e.former.canStart ## e.former.advance)
        add("engineFinished", e.completion.finished)
        add("holdBusy", v.engineHolds.busy)
        add("holdCredit", v.engineHolds.credit)
        for (id <- 0 until 2) {
          val c = dpl.candidates(id)
          add(s"cand${id}Held", c.ctx.hm(v.engineHolds.HELD))
          add(s"cand${id}Queued", c.ctx.hm(v.engineHolds.QUEUED))
        }
      }
    })

    val idle = Reg(UInt(20 bits)) init(0)
    when(commits.orR || wfi) { idle := 0 } elsewhen (idle =/= idle.maxValue) { idle := idle + 1 }
    val data = RegNext(Cat(fields.map(_._2).reverse))
    idle.addAttribute("mark_debug", "true")
    data.addAttribute("mark_debug", "true")
    var at = 0
    for ((name, bits) <- fields) { println(s"hang-probe field $name $at ${widthOf(bits)}"); at += widthOf(bits) }
    buildBefore.release()
  }
}
