-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S33.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S33.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 90 0x34244014143024143004042)

private def roles : Bank :=
  (.block 0 0)

private def heads : Bank :=
  (.block 0 0)

private def tails : Bank :=
  (.block 0 0)

private def input : Bank :=
  (.block 79 0x80000c0000000000000200001c0000404000020400001)

private def output : Bank :=
  (.block 79 0x80000c0000000000000200001c0000404000020400001)

def stage : Stage := ⟨4, 0, DiskReplay.right02Products.width, DiskReplay.right02Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.right02Products.bits, 1, DiskReplay.right02Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S33
