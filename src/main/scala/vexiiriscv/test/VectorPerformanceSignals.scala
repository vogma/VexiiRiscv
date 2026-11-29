package vexiiriscv.test

import spinal.core._
import spinal.core.sim._
import spinal.lib._
import vexiiriscv.Global
import vexiiriscv.decode.Decode
import vexiiriscv.execute.vector.VectorPlugin

/** Optional simulation observations of accepted work and blocked boundaries. */
class VectorPerformanceSignals(plugin: VectorPlugin) extends Area {
  require(plugin.queueDepth > 0 && plugin.withMemory)
  private val v = plugin.logic
  private val q = v.e0.queue.q
  def tap[T <: Data](d: T): T = CombInit(d).simPublic()
  val pc = tap(Global.expendPc(v.e0(Global.PC), 64))
  val instruction = tap(v.e0(Decode.UOP))
  val accept = tap(v.whitebox.queueAccept)
  val acceptTag = tap(v.whitebox.queueAcceptTag)
  val start = tap(q.pop)
  val startTag = tap(q.head.tag)
  val startElement = tap(q.head.element)
  val complete = tap(v.whitebox.queueComplete)
  val completeTag = tap(v.whitebox.queueRunningTag)
  val issue = tap(v.arithmetic.running.pull() && v.arithmetic.issueFire.pull())
  val issueTag = tap(if (plugin.overlapIssue) v.arithmetic.lifecycle.issueTag.pull() else q.runningTag)
  val issueLast = tap(v.arithmetic.issue.last.pull())
  val rawWait = tap(v.arithmetic.running.pull() && !v.arithmetic.issueFire.pull())
  val write = tap(v.arithmetic.io.write.valid.pull())
  val writeTag = tap(if (plugin.overlapIssue) v.arithmetic.io.writeTag.pull() else q.runningTag)
  val progress = tap(if (plugin.chaining) v.arithmetic.io.progress.valid.pull() else False)
  val progressTag = tap(if (plugin.chaining) v.arithmetic.io.progress.tag.pull() else U(0, 3 bits))
  val compressOverlap = plugin.beatCompress && plugin.overlapIssue
  val compressIssue = tap(if (compressOverlap) v.arithmetic.running.pull() && v.arithmetic.issueFire.pull() && v.arithmetic.pack.issueCompress.pull() else False)
  val reserve = tap(if (compressOverlap) v.arithmetic.pack.issueCompress.pull() && v.arithmetic.issue.last.pull() else False)
  val x2 = tap(if (compressOverlap) v.arithmetic.x2.valid.pull() || v.arithmetic.x2.last.pull() else False)
  val x2Tag = tap(if (compressOverlap) v.arithmetic.packTags.x2.pull() else U(0, 3 bits))
  val x2Last = tap(v.arithmetic.x2.last.pull())
  val flush = tap(if (compressOverlap) v.arithmetic.pack.flushPending.pull() else False)
  val flushTag = tap(if (compressOverlap) v.arithmetic.pack.flushTag.pull() else U(0, 3 bits))
  val flushWrite = tap(RegNext(flush) init(False))
  val syncStart = tap(v.e0.sequencer.unitStarts)
  val syncDone = tap(v.e0.sequencer.unitDone)
  val config = tap(v.whitebox.configValid)
  // Memory behind queued arithmetic: first micro-op with work outstanding, load write and store issue beside it,
  // a load held for a unit write, and the end of a beat command's reads
  private val mo = plugin.memoryOverlap
  val memoryStart = tap(if (mo) v.memory.seq.fire && v.memory.dataFirst && (if (plugin.memoryCheck) !v.memory.check.sending else True) && !q.idle else False)
  val memoryWrite = tap(if (mo) v.loadWrite && !q.idle else False)
  val memoryStore = tap(if (mo) v.e0.fire && v.e0(plugin.MEM) && v.e0(Decode.UOP)(5) && (if (plugin.memoryCheck) !v.e0(v.DESCRIPTOR).check.enable else True) && !q.idle else False)
  val memoryConflict = tap(if (mo) v.memory.complete.conflict else False)
  val drained = tap(if (mo) q.memory.drained.valid else False)
  val drainedTag = tap(if (mo) q.memory.drained.payload else U(0, 3 bits))
  val checkCandidate = tap(if (plugin.memoryCheck) v.memory.check.sending else False)
  val checkDispatch = tap(if (plugin.memoryCheck) v.memory.check.sending && v.memory.seq.fire else False)
  val checkIssue = tap(if (plugin.memoryCheck) v.memory.issue.isValid && v.memory.issue(plugin.MEM) && v.memory.issue(v.DESCRIPTOR).check.enable else False)
  val checkResponse = tap(if (plugin.memoryCheck) v.memory.port.rsp.valid && v.memory.port.rsp.check.enable else False)
  val checkSlow = tap(if (plugin.memoryCheck) v.memory.port.rsp.check.slow else False)
  val checkRedo = tap(if (plugin.memoryCheck) v.memory.port.rsp.trap.valid else False)
  val checkStateWait = tap(if (plugin.memoryCheck) v.memory.check.statePending else False)
  val checkWait = tap(if (plugin.memoryCheck) v.memory.check.issued && !v.memory.check.passed else False)
  val checkFreeze = tap(if (plugin.memoryCheck) v.elp.isFreezed() else False)
  val checkRsWait = tap(if (plugin.memoryCheck) v.dp.logic.sequencer.onCandidates.zip(v.dp.logic.candidates).map { case (o, c) => o.oldest && c.rsHazards.orR }.orR else False)
  val checkCycles = plugin.memoryCheck generate new Area {
    val candidates, dispatches, waiting, freezes, sources = Reg(UInt(32 bits)) init(0)
    when(checkCandidate) { candidates := candidates + 1 }
    when(checkDispatch) { dispatches := dispatches + 1 }
    when(checkWait) { waiting := waiting + 1 }
    when(checkCandidate && checkFreeze) { freezes := freezes + 1 }
    when(checkCandidate && checkRsWait) { sources := sources + 1 }
    Seq(candidates, dispatches, waiting, freezes, sources).foreach(_.simPublic())
  }
  // Memory engine: commits, LSU requests (lost, held, issued), results, load words, completions and blocked formation
  private val md = plugin.memoryDecoupled
  private def eng[T <: Data](f: => T, zero: => T): T = tap(if (md) f else zero)
  val engineCommit = eng(v.engine.commit.valid, False)
  val engineCommitSlot = eng(v.engine.slots.pushPtr.resize(2), U(0, 2 bits))
  val engineCount = eng(v.engine.slots.count.resize(3), U(0, 3 bits))
  val engineFull = eng(v.memory.seq.valid && v.memory.check.sending && v.engine.slots.full, False)
  val engineRequest = eng(v.engine.lsu.cmd.valid, False)
  val engineHeld = eng(v.engine.lsuHeld, False)
  val engineFire = eng(v.engine.lsu.cmd.fire, False)
  val engineResult = eng(v.engine.result.take, False)
  val engineResultBits = eng(v.engine.lsu.rsp.ok.asBits ## v.engine.lsu.rsp.storeBufferHit ## v.engine.result.consumed ## v.engine.replay.rsp.store, B(0, 4 bits))
  val engineStale = eng(v.engine.lsu.rsp.valid && !v.engine.lsu.accept, False)
  val engineWrite = eng(v.engine.write.valid, False)
  val engineWriteWait = eng(v.engine.loads.count =/= 0 && !v.engine.writeFree, False)
  val engineDone = eng(v.engine.completion.finished, False)
  val engineDoneSlot = eng(v.engine.completion.k.resize(2), U(0, 2 bits))
  private val f = if (md) v.engine.former else null
  val engineFormWait = eng(f.active && !f.started && !f.canStart, False)
  val engineFormBits = eng(((f.d.storeBuffer =/= 0).asBits ## (!f.clear).asBits), B(0, 2 bits))
  val engineFormStall = eng(f.active && f.started && !f.advance, False)
  val engineHold = eng(v.engineHolds.busy, False)
  val engineCredit = eng(!v.engineHolds.credit, False)
  // Dispatch: why the two oldest candidates wait; bits 0 sources, 1 reservation, 2 flush, 3 fence, 4 held, 5 queue credit,
  // 6 older candidate, 7 halt, 8 freeze, 9 no lane, 10 hart taken
  private val dpl = v.dp.logic
  private val dp = v.dp
  val dispatchIds = 0 until (dpl.candidates.size min 2)
  val dispatchWait = dispatchIds.map(id => tap(dpl.candidates(id).ctx.valid && !dpl.candidates(id).fire))
  val dispatchBits = dispatchIds.map { id =>
    val c = dpl.candidates(id); val a = dpl.scheduler.arbiters(id)
    val held = if (md) c.ctx.hm(v.engineHolds.HELD) && v.engineHolds.busy else False
    val queued = if (md) c.ctx.hm(v.engineHolds.QUEUED) && !v.engineHolds.credit else False
    tap(c.ctx.uop ## B(0, 5 bits) ## (!dpl.scheduler.hartFree(id)(0)).asBits ## (!a.layerOh.orR).asBits ## v.elp.isFreezed().asBits ##
      dp.api.haltDispatch.asBits ## a.candHazard.asBits ## queued.asBits ## held.asBits ## c.fenceOlderHazards.asBits ##
      c.flushHazards.asBits ## c.reservationHazards.orR.asBits ## c.rsHazards.orR.asBits)
  }
  val state = Bits(9 bits)
  state(0) := q.running
  state(1) := v.e0.sel && v.e0.queue.queued && q.full
  state(2) := v.e0.sel && (v.e0(plugin.ARITH) || v.e0(plugin.ELEMENT)) && !v.e0.queue.queued && !q.idle
  state(3) := v.memory.seq.valid && v.memory.seq.first && !q.idle
  state(4) := v.vcs.accessHalted
  state(5) := v.e0.sel && v.e0(plugin.VSET)
  state(6) := v.e0.sel && (v.e0(plugin.ARITH) || v.e0(plugin.ELEMENT)) && !v.e0.queue.queued
  state(7) := v.arithmetic.io.busy || v.element.io.busy
  state(8) := v.memory.seq.valid
  state.simPublic()
}
