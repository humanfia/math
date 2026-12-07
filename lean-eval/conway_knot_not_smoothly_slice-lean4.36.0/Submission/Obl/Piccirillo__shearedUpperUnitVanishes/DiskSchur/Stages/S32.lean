-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S32.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S32.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S32

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 41 0x14142004041)

private def roles : Bank :=
  (.block 0 0)

private def heads : Bank :=
  (.block 0 0)

private def tails : Bank :=
  (.block 0 0)

private def input : Bank :=
  (.block 51 0x4000020400001)

private def output : Bank :=
  (.block 51 0x4000020400001)

def stage : Stage := ⟨2, 0, DiskReplay.right01Products.width, DiskReplay.right01Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.right01Products.bits, 1, DiskReplay.right01Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S32
