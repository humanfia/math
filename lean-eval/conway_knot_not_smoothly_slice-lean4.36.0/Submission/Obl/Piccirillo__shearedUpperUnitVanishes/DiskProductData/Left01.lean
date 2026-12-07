-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S01.lean (ef66185).

private def left01patterns : Pages :=
  (.block 14 0x8c05032)

private def left01slots : Pages :=
  (.block 0 0)

def left01Products : Products.Stage := ⟨4,left01patterns,0,left01slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
