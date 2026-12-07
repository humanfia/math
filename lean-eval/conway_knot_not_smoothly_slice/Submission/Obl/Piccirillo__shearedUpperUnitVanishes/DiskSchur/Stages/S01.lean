-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S01.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S01

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 39 0x403f013f3e)

private def roles : Bank :=
  (.block 0 0)

private def heads : Bank :=
  (.block 0 0)

private def tails : Bank :=
  (.block 0 0)

private def input : Bank :=
  (.block 23 0x200001400001)

private def output : Bank :=
  (.block 23 0x200001400001)

def stage : Stage := ⟨2, 0, DiskReplay.left01Products.width, DiskReplay.left01Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.left01Products.bits, 1, DiskReplay.left01Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S01
