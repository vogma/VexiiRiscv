package vexiiriscv.execute.vector

import spinal.core._
import spinal.lib._

// A checked unit-stride transfer, recorded when its instruction commits
case class VectorEngineDescriptor(vlen : Int, xlen : Int, pcWidth : Int, physicalWidth : Int, tagCount : Int, sbWidth : Int) extends Bundle {
  val byteWidth = log2Up(vlen) + 1 // group bytes, at most 8 registers
  val store = Bool()
  val size = UInt(2 bits) // log2 of the element bytes
  val masked = Bool()
  val vd = UInt(5 bits) // first register of the data group
  val startByte, endByte = UInt(byteWidth bits) // active group bytes [startByte, endByte)
  val virtual = UInt(xlen bits) // address of group byte startByte
  val pc = UInt(pcWidth bits)
  val page0, page1 = UInt(physicalWidth - 12 bits) // physical pages of the first and last byte
  val reads, writes = Bits(32 bits) // whole registers read (data of a store, v0 when masked) and written
  val snapshot = Bits(tagCount bits) // queue tags live at commit, all older
  val storeBuffer = UInt(sbWidth bits) // store-buffer entries pushed before the commit and not yet written
}

/**
 * Moves committed unit-stride transfers in commit order, one aligned L1 word per access, through its own LSU
 * requester. A transfer starts once older queued arithmetic no longer conflicts with its registers (the age
 * snapshot), the store-buffer entries older than its commit have completed and older engine loads no longer write
 * what it reads. Accesses wait in a replay buffer until their result; a failed one retries with every younger one.
 * Load words reach the VRF through a write buffer whenever no vector unit writes.
 */
class VectorMemoryEngine(p : VectorRegFileParam, vlen : Int, xlen : Int, pcWidth : Int, physicalWidth : Int,
                         wordBytes : Int, tagCount : Int, sbWidth : Int, val lsu : VectorEnginePort, slotCount : Int = 4,
                         scalarCompare : Boolean = false, oneReadPort : Boolean = false) extends Area {
  require(isPow2(slotCount) && slotCount >= 2)
  require(isPow2(wordBytes) && wordBytes <= p.beatBytes, "the L1 word may not be wider than a VRF word")
  val vrfBytes = p.beatBytes
  val slotWidth = log2Up(slotCount)
  def descriptor() = VectorEngineDescriptor(vlen, xlen, pcWidth, physicalWidth, tagCount, sbWidth)

  // Inputs
  val commit = Flow(descriptor())
  val tags = new Bundle {
    val live, completed = Bits(tagCount bits)
    val writes, reads = Vec.fill(tagCount)(Bits(32 bits))
  }
  val v0 = Bits(vlen bits)
  // Words a and a + 1 of a store access. With one port, an access that spans both reads them in turn.
  val reads = Vec.fill(if (oneReadPort) 1 else 2)(VrfReadPort(p))
  val readBlocked = Bool() // with one port: a reader of higher priority takes it this cycle
  val write = Flow(VrfWriteCmd(p))
  val writeFree = Bool() // no vector unit writes the VRF this cycle
  val lsuHeld = Bool() // the LSU holds the requests for a refill or a store-buffer drain

  // Descriptor slots, allocated and freed in commit order
  val slots = new Area {
    // With clock gating, a descriptor is clocked only when written: commit, store-buffer count-down or a completed tag
    val descWrite = p.clockGating generate Vec.fill(slotCount)(Bool())
    val desc = Vec.tabulate(slotCount)(k => VectorClockGate(p.clockGating, descWrite(k))(Reg(descriptor())))
    val live = Vec.fill(slotCount)(RegInit(False))
    val formed = Vec.fill(slotCount)(Reg(Bool())) // every access is in the replay buffer; register reads are done
    val accepted = Vec.fill(slotCount)(Reg(Bool())) // every access completed
    val readsLeft = Vec.fill(slotCount)(Reg(Bits(32 bits)))
    val pushPtr, donePtr = Reg(UInt(slotWidth bits)) init(0)
    val count = Reg(UInt(slotWidth + 1 bits)) init(0)
    val full = count === slotCount
    val busy = count =/= 0
    def older(k : Int, than : UInt) : Bool = live(k) && (U(k, slotWidth bits) - donePtr) < (than - donePtr)
  }

  // Store-buffer entries older than each commit, counted down as entries complete
  for (k <- 0 until slotCount) when(slots.live(k) && lsu.storeBuffer.free && slots.desc(k).storeBuffer =/= 0) {
    slots.desc(k).storeBuffer := slots.desc(k).storeBuffer - 1
  }
  // Snapshot tags drop out as they complete
  for (k <- 0 until slotCount) slots.desc(k).snapshot := slots.desc(k).snapshot & ~tags.completed

  // commit.snapshot excludes tags completing now; commit.storeBuffer counts this cycle's push and free
  for (k <- 0 until slotCount) when(commit.valid && slots.pushPtr === k) {
    slots.desc(k) := commit.payload
    slots.live(k) := True
    slots.formed(k) := False
    slots.accepted(k) := False
    slots.readsLeft(k) := commit.reads
  }
  when(commit.valid) { slots.pushPtr := slots.pushPtr + 1 }
  if (p.clockGating) for (k <- 0 until slotCount) slots.descWrite(k) := commit.valid && slots.pushPtr === k ||
    slots.live(k) && lsu.storeBuffer.free && slots.desc(k).storeBuffer =/= 0 || (slots.desc(k).snapshot & tags.completed).orR
  assert(!(commit.valid && slots.full), "vector memory transfer committed into a full engine")

  // Forms the accesses of one descriptor at a time, in commit order
  val former = new Area {
    val ptr = Reg(UInt(slotWidth bits)) init(0)
    val d = slots.desc(ptr)
    val active = slots.live(ptr) && !slots.formed(ptr)
    val started = RegInit(False)
    val gw = log2Up(vlen) + 3 // signed group-byte positions, from -wordBytes up to past the group end
    val g0 = Reg(SInt(gw bits)) // group byte of the access' first lane
    val pageOffset = Reg(UInt(12 bits))
    val second = Reg(Bool()) // on the last byte's page
    val virtual = Reg(UInt(xlen bits))
    val headMask = Reg(Bits(vlen bits))

    // Older work on the registers: queue entries of the snapshot, and older engine loads (with their buffered words)
    val snapWrites = (0 until tagCount).map(t => d.snapshot(t) ? tags.writes(t) | B(0, 32 bits)).reduce(_ | _)
    val snapReads = (0 until tagCount).map(t => d.snapshot(t) ? tags.reads(t) | B(0, 32 bits)).reduce(_ | _)
    val olderWrites = (0 until slotCount).map(k => slots.older(k, ptr) ? slots.desc(k).writes | B(0, 32 bits)).reduce(_ | _)
    val clear = !((d.reads | d.writes) & snapWrites).orR && !(d.writes & snapReads).orR && !(d.reads & olderWrites).orR
    val canStart = active && !started && clear && d.storeBuffer === 0

    val loMod = d.virtual.resize(log2Up(wordBytes)).resize(gw)
    when(canStart) {
      started := True
      g0 := (d.startByte.resize(gw) - loMod).asSInt
      pageOffset := d.virtual(11 downto 0) & ~U(wordBytes - 1, 12 bits)
      second := False
      virtual := d.virtual & ~U(wordBytes - 1, xlen bits)
      headMask := v0
      for (k <- 0 until slotCount) when(ptr === k && d.masked) { slots.readsLeft(k)(0) := False } // v0 is read once, here
    }

    // The access at g0: its lanes, its VRF words a and a + 1 and the byte offset of lane 0 in word a
    val lanes = for (q <- 0 until wordBytes) yield new Area {
      val g = g0 + q
      val inRange = g >= d.startByte.resize(gw).asSInt && g < d.endByte.resize(gw).asSInt
    }
    val maskBits = new Area {
      val elementShift = d.size.resize(log2Up(gw + 1))
      val first = (g0 >> elementShift) + wordBytes // element of lane 0, offset so it is never negative
      val window = ((headMask ## B(0, wordBytes bits)) >> first.asUInt).resize(2 * wordBytes)
      val rest = (g0.asBits.asUInt.resize(3) & ((U(1, 4 bits) << d.size) - 1).resize(3)) // lane 0's byte in its element
      val bits = for (q <- 0 until wordBytes) yield window(((rest.resize(log2Up(wordBytes) + 4) + q) >> d.size).resize(log2Up(2 * wordBytes)))
    }
    val mask = B(lanes.zip(maskBits.bits).map { case (l, m) => l.inRange && (!d.masked || m) })
    val word = (g0 >> log2Up(vrfBytes)).resize(p.addressWidth + 1)
    val offset = g0.asUInt.resize(log2Up(vrfBytes))
    val last = g0 + wordBytes >= d.endByte.resize(gw).asSInt
    val base = (d.vd.resize(p.addressWidth) << p.beatWidth).resize(p.addressWidth)
    val wordAddress = (base.resize(p.addressWidth + 1).asSInt + word).asUInt.resize(p.addressWidth)
    val physical = ((second ? d.page1 | d.page0) @@ pageOffset).resize(physicalWidth)

    // Stage 1 holds the access while its store data is read
    val stage = new Area {
      val valid = RegInit(False)
      val entry = Reg(VectorEngineEntry(p, wordBytes, physicalWidth, xlen, slotWidth))
    }
    val push = Bool()
    val ready = active && started && (!stage.valid || push)
    val advance = Bool()
    val dualRead = !oneReadPort generate new Area {
      advance := ready
      reads(0).cmd.valid := advance && d.store
      reads(0).cmd.payload := wordAddress
      reads(1).cmd.valid := advance && d.store
      reads(1).cmd.payload := wordAddress + 1
    }
    // Word a + 1 is read only when the access spans it. Word a then comes from an earlier cycle: it is word
    // a + 1 of the previous access of the transfer, kept, or else read on its own. Each word keeps its last
    // response, since the port serves other readers while the stage waits.
    val singleRead = oneReadPort generate new Area {
      val crossing = offset.resize(log2Up(vrfBytes) + 1) + wordBytes > vrfBytes
      val lowRead = RegInit(False)
      val carried = RegInit(False)
      val carryWord = Reg(UInt(p.addressWidth bits))
      val reuse = carried && carryWord === wordAddress
      val split = d.store && crossing && !lowRead && !reuse
      val granted = ready && d.store && !readBlocked
      val high = crossing && !split
      advance := ready && !split && (!d.store || !readBlocked)
      reads(0).cmd.valid := granted
      reads(0).cmd.payload := high ? (wordAddress + 1) | wordAddress
      when(advance) { lowRead := False }
      when(granted && split) { lowRead := True }
      val lowFresh = RegNext(granted && !high) init(False)
      val highFresh = RegNext(granted && high) init(False)
      val lowLast = Reg(Bits(p.dlen bits))
      val highLast = RegNextWhen(reads(0).rsp, highFresh)
      val low = lowFresh ? reads(0).rsp | lowLast
      val upper = highFresh ? reads(0).rsp | highLast
      when(lowFresh) { lowLast := reads(0).rsp }
      when(advance && d.store && crossing && reuse) { lowLast := upper } // word a + 1 of the previous access
      // The VRF words of a transfer do not change while it runs; the carry ends with the transfer
      when(advance && d.store && crossing) {
        carried := True
        carryWord := wordAddress + 1
      }
      when(canStart || advance && last) { carried := False }
    }
    when(push) { stage.valid := False }
    when(advance) {
      stage.valid := True
      stage.entry.address := physical
      stage.entry.store := d.store
      stage.entry.mask := mask
      stage.entry.word := wordAddress
      stage.entry.offset := offset
      stage.entry.slot := ptr
      stage.entry.last := last
      stage.entry.virtual := virtual
      g0 := g0 + wordBytes
      virtual := virtual + wordBytes
      val nextOffset = pageOffset.resize(13) + wordBytes
      pageOffset := nextOffset.resize(12)
      when(nextOffset.msb) { second := True }
      when(last) {
        started := False
        for (k <- 0 until slotCount) when(ptr === k) {
          slots.formed(k) := True
          slots.readsLeft(k) := 0
        }
        ptr := ptr + 1
      }
    }
    // Store data in memory lane order: lane q takes group byte g0 + q from word a or a + 1
    val pair = if (oneReadPort) singleRead.upper ## singleRead.low else reads(1).rsp ## reads(0).rsp
    val storeData = (pair >> (stage.entry.offset << 3)).resize(wordBytes * 8)
  }

  // Accesses between formation and their result; tags name the entry and the retry epoch
  val replay = new Area {
    val depth = 4
    // With clock gating, an entry and its data are clocked only when formed
    val formWrite = p.clockGating generate Vec.fill(depth)(Bool())
    val formDomain = VectorClockGate.domains(p.clockGating, depth)(formWrite(_))
    val entries = Vec.tabulate(depth)(k => VectorClockGate.in(formDomain, k)(Reg(VectorEngineEntry(p, wordBytes, physicalWidth, xlen, slotWidth))))
    val data = Vec.tabulate(depth)(k => VectorClockGate.in(formDomain, k)(Reg(Bits(wordBytes * 8 bits))))
    val head, issue, tail = Reg(UInt(log2Up(depth) + 1 bits)) init(0)
    val epoch = RegInit(False)
    def at(ptr : UInt) = ptr.resize(log2Up(depth))
    val full = (tail - head) === depth
    former.push := former.stage.valid && !full
    if (p.clockGating) for (k <- 0 until depth) formWrite(k) := former.push && at(tail) === k
    when(former.push) {
      entries(at(tail)) := former.stage.entry
      data(at(tail)) := former.storeData
      tail := tail + 1
    }
    val cmd = entries(at(issue))
    lsu.cmd.valid := issue =/= tail
    lsu.cmd.address := cmd.address
    lsu.cmd.store := cmd.store
    lsu.cmd.mask := cmd.mask
    lsu.cmd.data := data(at(issue))
    lsu.cmd.tag := (epoch ## at(issue)).asUInt
    when(lsu.cmd.fire) { issue := issue + 1 }

    val expected = (epoch ## at(head)).asUInt
    lsu.accept := lsu.rsp.tag === expected && head =/= issue
    val tagged = entries(lsu.rsp.tag.resize(log2Up(depth)))
    lsu.virtual := tagged.virtual
    lsu.pc := slots.desc(tagged.slot).pc
    val rsp = entries(at(head))
  }

  // Load words in VRF order. A word that the next access still writes waits in the accumulator.
  val loads = new Area {
    val depth = 4
    // With clock gating, a buffer entry is clocked only when a response may fill it
    val bufferWrite = p.clockGating generate Vec.fill(depth)(Bool())
    val buffer = Vec.tabulate(depth)(i => VectorClockGate(p.clockGating, bufferWrite(i))(Reg(VectorEngineWrite(p, slotWidth))))
    val valid = Vec.fill(depth)(RegInit(False))
    val wrPtr, rdPtr = Reg(UInt(log2Up(depth) bits)) init(0)
    val count = Reg(UInt(log2Up(depth) + 1 bits)) init(0)
    val acc = new Area {
      val valid = RegInit(False)
      val word = Reg(UInt(p.addressWidth bits))
      val data = Reg(Bits(p.dlen bits))
      val mask = Reg(Bits(vrfBytes bits))
      val slot = Reg(UInt(slotWidth bits))
    }

    val e = replay.rsp
    val placed = (lsu.rsp.data.resize(2 * p.dlen) << (e.offset << 3)).resize(2 * p.dlen)
    val placedMask = (e.mask.resize(2 * vrfBytes) << e.offset).resize(2 * vrfBytes)
    val lowMask = placedMask(vrfBytes - 1 downto 0)
    val highMask = placedMask(2 * vrfBytes - 1 downto vrfBytes)
    val mergedData = Cat((0 until vrfBytes).map(b => lowMask(b) ? placed(b * 8, 8 bits) | acc.data(b * 8, 8 bits)))
    val mergedMask = (acc.valid ? acc.mask | B(0, vrfBytes bits)) | lowMask
    val reachesEnd = e.offset.resize(log2Up(vrfBytes) + 1) + wordBytes >= vrfBytes
    val crossing = e.offset.resize(log2Up(vrfBytes) + 1) + wordBytes > vrfBytes
    val first, second = Flow(VectorEngineWrite(p, slotWidth))
    first.valid := (reachesEnd || e.last) && mergedMask =/= 0
    first.address := e.word
    first.data := mergedData
    first.mask := mergedMask
    first.slot := e.slot
    second.valid := e.last && crossing && highMask =/= 0
    second.address := e.word + 1
    second.data := placed(2 * p.dlen - 1 downto p.dlen)
    second.mask := highMask
    second.slot := e.slot
    val needed = U(first.valid).resize(log2Up(depth) + 1) + U(second.valid).resize(log2Up(depth) + 1)
    val pop = count =/= 0 && writeFree
    val room = (depth - count + U(pop).resize(log2Up(depth) + 1)) >= needed
    def update(consumed : Bool) : Unit = when(consumed) {
      acc.slot := e.slot
      when(reachesEnd || e.last) {
        acc.valid := crossing && !e.last
        acc.word := e.word + 1
        acc.data := placed(2 * p.dlen - 1 downto p.dlen)
        acc.mask := highMask
      } otherwise {
        acc.valid := True
        acc.word := e.word
        acc.data := mergedData
        acc.mask := mergedMask
      }
      when(first.valid) {
        buffer(wrPtr) := first.payload
        valid(wrPtr) := True
      }
      when(second.valid) {
        val ptr = first.valid ? (wrPtr + 1) | wrPtr
        buffer(ptr) := second.payload
        valid(ptr) := True
      }
      wrPtr := wrPtr + needed.resized
    }
    write.valid := pop
    write.payload.address := buffer(rdPtr).address
    write.payload.data := buffer(rdPtr).data
    write.payload.mask := buffer(rdPtr).mask
    when(pop) {
      valid(rdPtr) := False
      rdPtr := rdPtr + 1
    }
    if (p.clockGating) for (i <- 0 until depth) bufferWrite(i) := lsu.rsp.valid && lsu.accept &&
      (first.valid && wrPtr === i || second.valid && (first.valid ? (wrPtr + 1) | wrPtr) === i)
    def holds(slot : UInt) : Bool = (0 until depth).map(i => valid(i) && buffer(i).slot === slot).orR || acc.valid && acc.slot === slot
    assert(!(lsu.rsp.valid && lsu.accept && !e.store && acc.valid && (acc.word =/= e.word || acc.slot =/= e.slot)),
      "vector engine load accumulator out of step")
  }

  // Results at the LSU control stage
  val result = new Area {
    val e = replay.rsp
    val take = lsu.rsp.valid && lsu.accept
    val done = take && (lsu.rsp.ok || lsu.rsp.error)
    val room = e.store || loads.room
    val consumed = done && room
    val retry = take && !consumed
    val error = RegInit(False) setWhen(take && lsu.rsp.error)
    assert(!(take && lsu.rsp.error), "bus error on a committed vector transfer")
    if (!scalarCompare) assert(!(take && lsu.rsp.storeBufferHit), "committed vector transfer hit the store buffer")
    when(consumed) {
      replay.head := replay.head + 1
      for (k <- 0 until slotCount) when(e.last && e.slot === k) { slots.accepted(k) := True }
    }
    when(retry) {
      replay.epoch := !replay.epoch
      replay.issue := replay.head
    }
    loads.update(consumed && !e.store)
    val pushed = (consumed && !e.store) ? loads.needed | U(0, widthOf(loads.needed) bits)
    loads.count := loads.count + pushed - U(loads.pop).resized
  }

  // The oldest descriptor completes once its accesses did and, for a load, its words are in the VRF
  val completion = new Area {
    val k = slots.donePtr
    val d = slots.desc(k)
    val finished = slots.live(k) && slots.accepted(k) && (d.store || !loads.holds(k))
    val done = finished ? UIntToOh(k, slotCount) | B(0, slotCount bits)
    when(finished) {
      slots.live(k) := False
      slots.donePtr := slots.donePtr + 1
    }
    slots.count := slots.count + U(commit.valid).resized - U(finished).resized
  }

  // Register footprints for younger queue entries: writes until completion, reads until formation
  val live = slots.live.asBits
  val writes = Vec((0 until slotCount).map(k => (slots.live(k) && !slots.desc(k).store) ? slots.desc(k).writes | B(0, 32 bits)))
  val readsHeld = Vec((0 until slotCount).map(k => slots.live(k) ? slots.readsLeft(k) | B(0, 32 bits)))

  // Scalar accesses that touch a 64-byte line of a live transfer, on either of its pages. One that retries holds
  // younger scalar memory at dispatch until the engine is idle.
  val scalar = new Area {
    val page = lsu.scalar.address(physicalWidth - 1 downto 12)
    val line = lsu.scalar.address(11 downto 6)
    val hits = for (k <- 0 until slotCount) yield {
      val d = slots.desc(k)
      val last = d.virtual(11 downto 0).resize(13) + (d.endByte - d.startByte - 1).resize(13) // page offset of the last byte
      val (first, end, crosses) = (d.virtual(11 downto 6), last(11 downto 6), last.msb)
      slots.live(k) && (page === d.page0 && line >= first && (crosses || line <= end) ||
        page === d.page1 && line <= end && (crosses || line >= first))
    }
    lsu.scalar.hit := Bool(scalarCompare) && hits.orR
    val waiting = RegInit(False) setWhen(lsu.scalar.retry) clearWhen(!slots.busy)
  }

  // A request the LSU did not take, counted while it is not held for a refill or the store buffer
  val starvation = new Area {
    val waiting = lsu.cmd.valid && !lsu.cmd.ready && !lsuHeld
    val counter = Reg(UInt(9 bits)) init(0)
    when(lsu.cmd.fire || !lsu.cmd.valid) { counter := 0 } elsewhen(waiting && !counter.msb) { counter := counter + 1 }
    lsu.starving := counter >= 16 && lsu.cmd.valid
    assert(!counter.msb, "vector engine got no LSU slot for 256 cycles")
  }
}

case class VectorEngineEntry(p : VectorRegFileParam, wordBytes : Int, physicalWidth : Int, xlen : Int, slotWidth : Int) extends Bundle {
  val address = UInt(physicalWidth bits)
  val store, last = Bool()
  val mask = Bits(wordBytes bits) // active lanes
  val word = UInt(p.addressWidth bits) // VRF word a of lane 0
  val offset = UInt(log2Up(p.beatBytes) bits) // lane 0's byte in word a
  val slot = UInt(slotWidth bits)
  val virtual = UInt(xlen bits)
}

case class VectorEngineWrite(p : VectorRegFileParam, slotWidth : Int) extends Bundle {
  val address = UInt(p.addressWidth bits)
  val data = Bits(p.dlen bits)
  val mask = Bits(p.beatBytes bits)
  val slot = UInt(slotWidth bits)
}
