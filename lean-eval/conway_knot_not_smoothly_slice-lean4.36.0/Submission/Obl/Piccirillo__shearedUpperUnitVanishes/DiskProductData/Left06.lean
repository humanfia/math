-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S06.lean (ef66185).

private def left06patterns : Pages :=
  (.block 31 0x29b93200d2734601a4e02c6941c850d9ab13a00a56347014ac02e688d159c050228b9b05621437)

private def left06slots : Pages :=
  (.block 0 0)

def left06Products : Products.Stage := ⟨8,left06patterns,0,left06slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
