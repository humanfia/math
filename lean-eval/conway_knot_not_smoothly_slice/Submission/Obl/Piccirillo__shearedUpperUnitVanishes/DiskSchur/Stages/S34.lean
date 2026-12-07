-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S34.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S34.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 233 0x10000024346024244024246044245024144004245024144034144014043)

private def roles : Bank :=
  (.block 129 0x100030002000000000000000400000000)

private def heads : Bank :=
  (.block 46 0x380040020006)

private def tails : Bank :=
  (.block 22 0x80000c00000)

private def input : Bank :=
  (.block 79 0x100002000000000000001000040000000200007020000500000000000000800010000000100001c080000c0000002000028200001c0000904000040400001)

private def output : Bank :=
  (.block 79 0x200005020000300000000000000000000000000000000000000000000002000028200001c0000904000040400001)

def stage : Stage := ⟨9, 2, DiskReplay.right03Products.width, DiskReplay.right03Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.right03Products.bits, 1, DiskReplay.right03Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S34
