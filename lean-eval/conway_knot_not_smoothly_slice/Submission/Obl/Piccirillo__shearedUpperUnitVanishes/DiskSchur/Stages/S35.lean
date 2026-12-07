-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Stages/S35.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Stages/S35.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- Original pre-cancellation generator IDs. The last destination is the marked row.

private def vertices : Bank :=
  (.block 236 0x94244074143024143054042014244034143084143064042004042043f41)

private def roles : Bank :=
  (.block 0 0)

private def heads : Bank :=
  (.block 0 0)

private def tails : Bank :=
  (.block 0 0)

private def input : Bank :=
  (.block 79 0x4000090000000400012040000a800020080001c08000100000000000000000000000000000000004000050000000800012080000b0000201000010080000e0000502000038200001c0000604000020400001)

private def output : Bank :=
  (.block 79 0x4000090000000400012040000a800020080001c08000100000000000000000000000000000000004000050000000800012080000b0000201000010080000e0000502000038200001c0000604000020400001)

def stage : Stage := ⟨10, 0, DiskReplay.right04Products.width, DiskReplay.right04Products.patterns,
  vertices, roles, heads, tails, input, output,
  ⟨DiskReplay.right04Products.bits, 1, DiskReplay.right04Products.slots⟩⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S35
