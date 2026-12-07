-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S04.lean (ef66185).

private def left04patterns : Pages :=
  (.block 23 0x4523018a2064c9500410a1a812345)

private def left04slots : Pages :=
  (.block 49 0x2020202020005040101010005)

def left04Products : Products.Stage := ⟨6,left04patterns,2,left04slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
