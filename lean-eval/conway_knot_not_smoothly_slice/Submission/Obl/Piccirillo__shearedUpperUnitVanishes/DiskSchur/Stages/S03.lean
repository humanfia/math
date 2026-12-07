-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S03.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S03

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 161 0x1000001403d003f3c033f3c023e3b033e3a023d39)

private def roles : Bank :=
  (.block 0 0)

private def heads : Bank :=
  (.block 0 0)

private def tails : Bank :=
  (.block 0 0)

private def input : Bank :=
  (.block 79 0x200003000000000000004000050000000000000080000a0000001000010080000c0000002080018104001c1000202040020400001)

private def output : Bank :=
  (.block 79 0x200003000000000000004000050000000000000080000a0000001000010080000c0000002080018104001c1000202040020400001)

def stage : Stage := ⟨6, 0, DiskReplay.left03Products.width, DiskReplay.left03Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.left03Products.bits, 1, DiskReplay.left03Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S03
