-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Left02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S02.lean (ef66185).

private def left02patterns : Pages :=
  (.block 14 0x8c04123)

private def left02slots : Pages :=
  (.block 49 0x2020080808102000000000000)

def left02Products : Products.Stage := ⟨4,left02patterns,1,left02slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
