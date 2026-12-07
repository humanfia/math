-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S34.lean (ef66185).

private def right03patterns : Pages :=
  (.block 23 0x4523018a20648d140500a9a134052)

private def right03slots : Pages :=
  (.block 49 0x2000101000002000000000000)

def right03Products : Products.Stage := ⟨6,right03patterns,1,right03slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
