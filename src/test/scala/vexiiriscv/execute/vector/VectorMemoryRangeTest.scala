package vexiiriscv.execute.vector

import org.scalatest.funsuite.AnyFunSuite
import spinal.core.sim._

class VectorMemoryRangeTest extends AnyFunSuite {
  for (xlen <- Seq(32, 64)) test(s"vector memory endpoints RV$xlen") {
    SimConfig.compile(new VectorMemoryRange(xlen, 256, 9, 8)).doSim { dut =>
      def check(base : BigInt, vl : Int, start : Int, size : Int, form : Int = 0, nf : Int = 0): Unit = {
        val width = Seq(0, 5, 6, 7)(size)
        dut.io.uop #= (BigInt(nf) << 29) | (BigInt(form) << 20) | (BigInt(width) << 12)
        dut.io.base #= base
        dut.io.vl #= vl
        dut.io.vstart #= start
        sleep(1)
        val evl = if (form == 8) (nf + 1) * 32 / (1 << size) else if (form == 11) (vl + 7) / 8 else vl
        val lo = base + (BigInt(start) << size)
        val end = base + (BigInt(evl) << size)
        val mask = (BigInt(1) << xlen) - 1
        assert(dut.io.lo.toBigInt == (lo & mask))
        assert(dut.io.last.toBigInt == ((end - 1) & mask))
        assert(dut.io.invalid.toBoolean == (start >= evl || end > mask || lo > mask || base % (1 << size) != 0))
      }
      for (size <- 0 to 3; vl <- Seq(0, 1, 7, 32); start <- Seq(0, 1, 3, 31, 255); base <- Seq(BigInt(0x80000ff8L), BigInt(0x80000fffL))) check(base, vl, start, size)
      for (nf <- Seq(0, 1, 3, 7); size <- 0 to 3; start <- Seq(0, 1, 17, 255)) check(0x80000ff8L, 0, start, size, 8, nf)
      for (vl <- Seq(0, 1, 7, 8, 9, 255, 256); start <- Seq(0, 1, 31)) check(0x80000ff8L, vl, start, 0, 11)
      check((BigInt(1) << xlen) - 8, 16, 0, 0)
      check(0x80001000L, 256, 255, 0)
    }
  }
}
