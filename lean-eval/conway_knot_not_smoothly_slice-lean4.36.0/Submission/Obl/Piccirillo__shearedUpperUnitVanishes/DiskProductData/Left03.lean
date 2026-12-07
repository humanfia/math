-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S03.lean (ef66185).

private def left03patterns : Pages :=
  (.block 23 0x8a46031440c992a00821435)

private def left03slots : Pages :=
  (.block 0 0)

def left03Products : Products.Stage := ⟨6,left03patterns,0,left03slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
