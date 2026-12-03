package vexiiriscv.execute.vector

import spinal.core._

// Latch-based clock gate. VECTOR_SG13G2_CLOCK_GATING maps it onto the SG13G2 ICG cell.
class VectorClockGate extends BlackBox {
  val io = new Bundle {
    val clk = in Bool()
    val enable = in Bool()
    val gclk = out Bool()
  }
  noIoPrefix()
  setDefinitionName("VectorClockGate", noMerge = false)
  setInlineVerilog(
    """module VectorClockGate(input clk, input enable, output gclk);
      |`ifdef VECTOR_SG13G2_CLOCK_GATING
      |  sg13g2_lgcp_1 icg (.CLK(clk), .GATE(enable), .GCLK(gclk));
      |`else
      |  reg enabled;
      |  always @(clk or enable) if (!clk) enabled <= enable;
      |  assign gclk = clk & enabled;
      |`endif
      |endmodule
      |""".stripMargin)
}

object VectorClockGate {
  // A domain clocked only in cycles with enable set; its registers have no reset.
  def domain(enable: Bool): ClockDomain = {
    val parent = ClockDomain.current
    val gate = new VectorClockGate
    gate.io.clk := parent.readClockWire
    gate.io.enable := enable && parent.isClockEnableActive
    ClockDomain(gate.io.gclk, config = ClockDomainConfig(resetKind = BOOT)).setSynchronousWith(parent)
  }

  // Registers built by `body`: plain when off, else in a domain clocked only while `enable` holds.
  def apply[T](on: Boolean, enable: => Bool)(body: => T): T =
    if (on) domain(enable)(body) else body

  // n gated domains to share between several banks; empty when off
  def domains(on: Boolean, n: Int)(enable: Int => Bool): Seq[ClockDomain] =
    if (on) (0 until n).map(k => domain(enable(k))) else Nil
  def in[T](domains: Seq[ClockDomain], k: Int)(body: => T): T =
    if (domains.nonEmpty) domains(k)(body) else body
}
