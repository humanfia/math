-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S02.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S02

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 111 0x403e013f3d013f3d013e3b013e3d)

private def roles : Bank :=
  (.block 33 0x100000002)

private def heads : Bank :=
  (.block 29 0x10008000)

private def tails : Bank :=
  (.block 23 0x400003)

private def input : Bank :=
  (.block 51 0x400005000000080000800000000000020400181020014000030200002)

private def output : Bank :=
  (.block 51 0x400005000000080000800000000000020400181020018000000000000)

def stage : Stage := ⟨5, 1, DiskReplay.left02Products.width, DiskReplay.left02Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.left02Products.bits, 1, DiskReplay.left02Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S02
