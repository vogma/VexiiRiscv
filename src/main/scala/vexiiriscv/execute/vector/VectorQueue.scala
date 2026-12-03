package vexiiriscv.execute.vector

import spinal.core._
import spinal.lib._

case class VectorWordProgress(p: VectorRegFileParam, tagWidth: Int) extends Bundle {
  val tag = UInt(tagWidth bits)
  val address = UInt(p.addressWidth bits)
}

// One accepted arithmetic instruction: the command of the unit that runs it and its tag
// compact keeps one command: an element command is the arithmetic one's fields, with its own scalar,
// and the written registers are the aligned group of 2^span registers at vd
case class VectorQueueEntry(p: VectorRegFileParam, xlen: Int, tagWidth: Int, slides: Boolean = false,
                            beatCompress: Boolean = false, overlap: Boolean = false, beatMul: Boolean = false, chaining: Boolean = false,
                            engineSlots: Int = 0, compact: Boolean = false) extends Bundle {
  require(!compact || slides && beatMul)
  val shadow = chaining generate Bool()
  val element = Bool()
  val arith = VectorArithmeticCmd(p, xlen, slides, beatCompress, beatMul)
  val elem = !compact generate VectorElementCmd(p, xlen)
  val tag = UInt(tagWidth bits)
  // Registers the instruction reads and writes, whole registers; used by overlapped issue only
  val reads = overlap generate Bits(32 bits)
  val writes = (overlap && !compact) generate Bits(32 bits)
  val span = (overlap && compact) generate UInt(2 bits)
  val engine = (engineSlots > 0) generate Bits(engineSlots bits) // memory transfers that were live at accept, all older

  def elemCmd: VectorElementCmd = if (!compact) elem else {
    val c = VectorElementCmd(p, xlen)
    c.vd := arith.vd; c.vs1 := arith.vs1; c.vs2 := arith.vs2
    c.vl := arith.vl; c.vlmax := arith.vlmax; c.sew := arith.sew; c.op := arith.mulOp
    c.scalar := arith.scalar; c.scalarOperand := arith.scalarOperand; c.unmasked := arith.unmasked
    c.signed := arith.signed; c.signedVs1 := arith.signedVs1; c.negate := arith.negate; c.vxrm := arith.vxrm
    c
  }
  def writeRegs: Bits = if (!compact) writes else {
    val high = (B"11111" << span).resize(5)
    B((0 until 32).map(r => ((B(r, 5 bits) ^ arith.vd.asBits) & high) === 0))
  }
  // Registers of the group counted from vd
  def writeRun: Bits = if (!compact) (writes >> arith.vd).resize(8) else B((0 until 8).map(r => U(r, 3 bits) < (U(1, 4 bits) << span)))
}

/**
 * Waiting FIFO of `depth` accepted arithmetic instructions in front of the beat and element units; at most
 * depth + 1 are outstanding and they complete in accept order. Without overlap the head starts once no instruction
 * runs. With overlap a beat command also starts behind running beat commands once the unit is ready and it reads no
 * register they still write; element commands run alone. full and idle are registered from the next
 * state, so they are exact in every cycle.
 * memoryOverlap also tracks the registers every outstanding instruction reads and writes, so that a memory
 * instruction can start behind them: a beat command's reads end at its drain event, everything else at completion.
 */
class VectorQueue(p: VectorRegFileParam, xlen: Int, val depth: Int, slides: Boolean = false, beatCompress: Boolean = false,
                  val overlap: Boolean = false, beatMul: Boolean = false, val chaining: Boolean = false,
                  val classOverlap: Boolean = false, val memoryOverlap: Boolean = false, val engineSlots: Int = 0,
                  val compact: Boolean = false) extends Area {
  require(!chaining || overlap)
  require(!memoryOverlap || overlap)
  require(!classOverlap || beatMul && overlap)
  require(depth >= 1 && depth <= 4)
  require(engineSlots == 0 || memoryOverlap)
  val capacity = depth + 1
  val tagWidth = 3 // 2^3 > depth + 1, so no tag is reused while outstanding
  // compact counts tags modulo the capacity, so each per-tag table has one slot per outstanding instruction
  val tagCount = if (compact) capacity else 1 << tagWidth
  def nextOf(t: UInt): UInt = if (tagCount == (1 << tagWidth)) t + 1 else (t === tagCount - 1) ? U(0, tagWidth bits) | t + 1
  def distance(t: UInt, from: UInt): UInt = if (tagCount == (1 << tagWidth)) t - from else (t >= from) ? (t - from) | (t - from + tagCount)

  val push = Flow(VectorQueueEntry(p, xlen, tagWidth, slides, beatCompress, overlap, beatMul, chaining, engineSlots, compact)) // accept; the queue sets its tag
  val done = Bool() // the running unit's done, one per instruction in accept order
  val beatReady = overlap generate Bool() // the beat unit can take a command behind the running ones
  val beatTailMultiply = classOverlap generate Bool() // the beat unit is issuing a multiply command

  // With clock gating, an entry is clocked only when written: by a push, or by a finished engine slot
  val entryWrite = p.clockGating generate Vec.fill(depth)(Bool())
  val entries = Vec.tabulate(depth)(k => VectorClockGate(p.clockGating, entryWrite(k))(
    Reg(VectorQueueEntry(p, xlen, tagWidth, slides, beatCompress, overlap, beatMul, chaining, engineSlots, compact))))
  val count = Reg(UInt(log2Up(depth + 1) bits)) init(0)
  val ptrWidth = log2Up(depth) max 1
  val readPtr, writePtr = Reg(UInt(ptrWidth bits)) init(0)
  // Explicit wrap: a binary one is wrong for depth 3
  def next(ptr: UInt): UInt = if (depth == 1) U(0, ptrWidth bits) else (ptr === depth - 1) ? U(0, ptrWidth bits) | ptr + 1
  val nextTag = Reg(UInt(tagWidth bits)) init(0)
  def at(ptr: UInt) = if (depth == 1) entries(0) else entries(ptr)
  val head = at(readPtr)
  push.tag := nextTag

  // executing: started and not complete; runningTag is the oldest of them
  val executing = Reg(UInt(log2Up(capacity + 1) bits)) init(0)
  val running = executing =/= 0
  val runningElement = RegInit(False)
  val runningTag = Reg(UInt(tagWidth bits)) init(0)
  val complete = running && done

  val serial = overlap generate new Area {
    def of(e: VectorQueueEntry): Bool = e.element
    val running = RegInit(False) // the executing instruction runs alone
    // Destinations of the executing beat commands, by tag; a command counts until its completion
    val writes = Vec.fill(tagCount)(Reg(Bits(32 bits)))
    val compress = beatCompress && chaining generate Vec.fill(tagCount)(RegInit(False))
    val valid = Vec.fill(tagCount)(RegInit(False))
    val pending = (0 until tagCount).map(i => valid(i) ? writes(i) | B(0, 32 bits)).reduce(_ | _)
    val hazard = (head.reads & pending).orR
    val multiply = beatMul && !classOverlap generate (RegInit(False))
    val sameClass = beatMul && !classOverlap generate (multiply === head.arith.multiply)
    // Multiply results write one cycle later than ordinary ones, so an ordinary command waits one cycle
    // after a multiply's last issue; write order then follows issue order.
    val classReady = classOverlap generate !(beatTailMultiply && !head.arith.multiply)
    val admissionHazard = if (chaining && beatCompress) head.shadow && pending(0) || head.arith.compress && hazard else if (chaining) head.shadow && pending(0) else hazard
    val behind = if (classOverlap) !running && !of(head) && beatReady && !admissionHazard && classReady
      else if (beatMul) !running && !of(head) && beatReady && !admissionHazard && sameClass
      else !running && !of(head) && beatReady && !admissionHazard
  }
  // Committed memory transfers older than the head: it starts once none writes what it reads or writes and none
  // still reads what it writes, at register level
  val engine = (engineSlots > 0) generate new Area {
    val live, done = Bits(engineSlots bits) // a slot holds a transfer; it finished this cycle
    val writes, reads = Vec.fill(engineSlots)(Bits(32 bits))
    val hazard = (0 until engineSlots).map(k => head.engine(k) && live(k) &&
      ((head.writeRegs & (writes(k) | reads(k))) | (head.reads & writes(k))).orR).orR
  }
  if (p.clockGating) for (k <- 0 until depth)
    entryWrite(k) := push.valid && (if (depth == 1) True else writePtr === k) || (if (engineSlots > 0) engine.done.orR else False)
  val pop = if (engineSlots > 0) count =/= 0 && (!running || serial.behind) && !engine.hazard
    else if (overlap) count =/= 0 && (!running || serial.behind) else count =/= 0 && !running

  when(push.valid) {
    at(writePtr) := push.payload
    writePtr := next(writePtr)
    nextTag := nextOf(nextTag)
  }
  when(complete) {
    runningTag := nextOf(runningTag)
    runningElement := False
  }
  when(pop) {
    readPtr := next(readPtr)
    runningElement := head.element
    when(!running) { runningTag := head.tag }
  }
  if (overlap) {
    when(complete) {
      serial.running := False
      serial.valid(runningTag) := False
    }
    when(pop) {
      serial.running := serial.of(head)
      if (beatMul && !classOverlap) serial.multiply := head.arith.multiply
      serial.writes(head.tag) := head.writeRegs
      if (beatCompress && chaining) serial.compress(head.tag) := head.arith.compress
      serial.valid(head.tag) := True
    }
  }

  val words = chaining generate new Area {
    val maxWords = 8 * p.beatsPerReg
    val progress = Flow(VectorWordProgress(p, tagWidth))
    val reads = Vec.fill(3)(Flow(UInt(p.addressWidth bits)))
    val consumer = UInt(tagWidth bits)
    val base = Vec.fill(tagCount)(Reg(UInt(p.addressWidth bits)))
    val pending = Vec.fill(tagCount)(Reg(Bits(maxWords bits)))
    // All live tags are contiguous modulo 8; distances from the oldest define age.
    def older(a: UInt, b: UInt): Bool = distance(a, runningTag) < distance(b, runningTag)
    val ready = (0 until 3).map { port =>
      val blocked = (0 until tagCount).map { i =>
        val delta = (reads(port).payload - base(i)).resize(p.addressWidth + 1)
        val hit = delta < maxWords && pending(i)(delta.resize(log2Up(maxWords)))
        val finalNow = progress.valid && progress.tag === i && progress.address === reads(port).payload
        serial.valid(i) && older(U(i, tagWidth bits), consumer) && hit && !finalNow
      }.orR
      !reads(port).valid || !blocked
    }.andR
    for (i <- 0 until tagCount) {
      when(progress.valid && progress.tag === i) {
        val delta = progress.address - base(i)
        when(delta < maxWords) { pending(i)(delta.resize(log2Up(maxWords))) := False }
      }
      when(complete && runningTag === i) { pending(i) := 0 }
      when(pop && head.tag === i) {
        base(i) := (head.arith.vd.resize(p.addressWidth) << p.beatWidth).resized
        for (w <- 0 until maxWords) {
          pending(i)(w) := head.writeRun(w / p.beatsPerReg)
        }
      }
    }
    assert(!(pop && serial.valid(head.tag)), "vector queue reused a live tag")
    assert(!(progress.valid && !serial.valid(progress.tag)), "vector progress without live producer")
    if (beatCompress) assert(!(progress.valid && serial.compress(progress.tag)), "vector compress emitted word progress")
  }

  val memory = memoryOverlap generate new Area {
    val drained = Flow(UInt(tagWidth bits)) // the beat command of that tag consumed its last operand
    val reads = Vec.fill(tagCount)(Reg(Bits(32 bits)))
    val released = Vec.fill(tagCount)(RegInit(False))
    for (i <- 0 until tagCount) {
      when(drained.valid && drained.payload === i) { released(i) := True }
      when(pop && head.tag === i) {
        reads(i) := head.reads
        released(i) := False
      }
    }
    assert(!(drained.valid && (!serial.valid(drained.payload) || released(drained.payload))), "vector read release of a tag without live reads")
    assert(!(drained.valid && pop && head.tag === drained.payload), "vector read release of a tag being started")
    // Waiting entries: the count slots from readPtr, wrapping explicitly
    val occupied = (0 until depth).map(k => (0 until depth).map(r =>
      (if (depth == 1) True else readPtr === r) && count > ((k - r + depth) % depth)).orR)
    val waitingReads = (0 until depth).map(k => occupied(k) ? entries(k).reads | B(0, 32 bits)).reduce(_ | _)
    val waitingWrites = (0 until depth).map(k => occupied(k) ? entries(k).writeRegs | B(0, 32 bits)).reduce(_ | _)
    val pendingWrites = waitingWrites | serial.pending
    val pendingReads = waitingReads | (0 until tagCount).map(i =>
      (serial.valid(i) && !released(i)) ? reads(i) | B(0, 32 bits)).reduce(_ | _)
    // No outstanding write to what the memory instruction reads or writes, no outstanding read of what it writes
    def clear(memReads: Bits, memWrites: Bits): Bool =
      !((memReads | memWrites) & pendingWrites).orR && !(memWrites & pendingReads).orR
  }

  // Registers each live tag still reads and writes, for the age snapshot of a committed memory transfer
  val tags = (engineSlots > 0) generate new Area {
    val waiting = (0 until tagCount).map(t => (0 until depth).map(k => memory.occupied(k) && entries(k).tag === t))
    val live = B((0 until tagCount).map(t => serial.valid(t) || waiting(t).orR))
    val writes = Vec((0 until tagCount).map(t => (serial.valid(t) ? serial.writes(t) | B(0, 32 bits)) |
      (0 until depth).map(k => waiting(t)(k) ? entries(k).writeRegs | B(0, 32 bits)).reduce(_ | _)))
    val reads = Vec((0 until tagCount).map(t => ((serial.valid(t) && !memory.released(t)) ? memory.reads(t) | B(0, 32 bits)) |
      (0 until depth).map(k => waiting(t)(k) ? entries(k).reads | B(0, 32 bits)).reduce(_ | _)))
    val completed = complete ? UIntToOh(runningTag, tagCount) | B(0, tagCount bits)
    for (e <- entries; k <- 0 until engineSlots) when(engine.done(k)) { e.engine(k) := False }
  }

  val countNext = count + U(push.valid) - U(pop)
  val executingNext = executing + U(pop).resized - U(complete).resized
  count := countNext
  executing := executingNext
  val full = RegNext(if (engineSlots > 0) countNext.resize(executingNext.getWidth + 1) + executingNext === capacity || countNext === depth else countNext.resize(executingNext.getWidth + 1) + executingNext === capacity) init(False) // a head waiting on the engine can leave every slot waiting
  val idle = RegNext(countNext === 0 && executingNext === 0) init(True)

  assert(!(push.valid && full), "vector instruction accepted into a full queue")
  assert(!(push.valid && count === depth && !pop), "vector queue entry overwritten")
  assert(count <= depth && executing <= capacity, "vector queue over capacity")
  assert(!(full =/= (count.resize(executing.getWidth + 1) + executing === capacity || Bool(engineSlots > 0) && count === depth)), "vector queue full flag out of step")
  assert(!(idle =/= (count === 0 && !running)), "vector queue idle flag out of step")
  if (!overlap) assert(executing <= 1, "vector instructions overlap without overlapped issue")
  else {
    assert(!(serial.running && executing > 1), "vector instruction that runs alone overlaps another")
    assert(!(running && !serial.valid(runningTag)), "oldest executing vector instruction not tracked")
    if (classOverlap) assert(!(pop && running && beatTailMultiply && !head.arith.multiply), "vector ordinary command admitted during a multiply issue")
    if (beatMul) {
      if (!classOverlap) assert(!(pop && running && !serial.sameClass), "vector latency classes overlap")
      assert(!(pop && serial.valid(head.tag)), "vector queue reused a live execution tag")
    }
  }
  // Tags run without gaps from the oldest outstanding instruction to the next accept
  val oldestTag = running ? runningTag | head.tag
  def expectedTag = if (tagCount == (1 << tagWidth)) oldestTag + count.resize(tagWidth) + executing.resize(tagWidth) else {
    val sum = oldestTag.resize(tagWidth + 1) + count.resize(tagWidth + 1) + executing.resize(tagWidth + 1)
    ((sum >= tagCount) ? (sum - tagCount) | sum).resize(tagWidth)
  }
  assert(!((count =/= 0 || running) && nextTag =/= expectedTag),
    "vector queue tags not contiguous")
}
