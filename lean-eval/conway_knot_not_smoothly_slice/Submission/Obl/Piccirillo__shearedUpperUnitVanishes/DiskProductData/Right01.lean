-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S32.lean (ef66185).

private def right01patterns : Pages :=
  (.block 14 0x8c05032)

private def right01slots : Pages :=
  (.block 0 0)

def right01Products : Products.Stage := ⟨4,right01patterns,0,right01slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
