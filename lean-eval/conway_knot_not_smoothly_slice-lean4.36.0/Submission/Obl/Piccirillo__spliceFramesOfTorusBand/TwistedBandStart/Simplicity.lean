import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMotion
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart

open Submission.Lib.KirbyBands

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Each hexadecimal digit selects a separating direction for one pair of
half-open edges of the shortened polygon. -/
private def simplicityRows : List ℕ := [
  0x2ab008a002ba0022a60028200b792006b2200ba200,
  0x114a2144a61a4a61144a216b41112b41116b4b162,
  0x1136611361133661113661663111663111663311,
  0xa630a736a73300a73330a7a03337b03337b0033,
  0x9ab008b008a60028a60028900b792006b92000,
  0x119022aa221a70211a7021207b11207b11200,
  0x11a5211521117a211175216b911125711122,
  0x1136611ab11136611136611a31116631111,
  0xba30a836aa3330ab3330a8b93339b03331,
  0x60000a300960000a50000a60003b00003,
  0x6ab006a002a000226a0024a003742000,
  0x11900270027a0021170021200b11200,
  0x11aa21852216a22118a22122b11122,
  0x113a111a71114711116ba11731111,
  0x113828338a3338a13330a8b93331,
  0x66300a600660006a500007a0003,
  0x26600260026000226000222000,
  0x112002a002aa00212a0021200,
  0x11aa21852219622118a22122,
  0x1136611ab11166611166611,
  0xab30ab36ab6330a7b330a4,
  0x77300b300770007b50000,
  0x113b28338b3338b13330,
  0x1139111b61113611113,
  0x11bb21152217b22111,
  0x11902260026b00211,
  0x7ba007b002b00022,
  0x70000b300970000,
  0xab30b8378b3330,
  0x1137711b81113,
  0x11b521152111,
  0x119022bb221,
  0x9ba008a002,
  0xb730b6370,
  0x11377113,
  0x114b211,
  0x2ba022,
  0x77300,
  0x1130,
  0x113,
  0x11,
  0x1,
  0x0]

theorem shortened_simple : Simple (shortened.map Vertex.point) := by
  have ok : IntegerMotion.check shortened shortened simplicityRows = true := by decide +kernel
  exact (IntegerMotion.checked ok).2.1

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart
