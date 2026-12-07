-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskProductData/Right04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductStage

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskProductData/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

-- The matching bank and physical slots are those of o059/x0206,
-- DiskSchur/Stages/S35.lean (ef66185).

private def right04patterns : Pages :=
  (.block 31 0x33a29180e7451032a8ec460351d840ca939a300d2701634a2e680c4c915d8058a2b83102451637)

private def right04slots : Pages :=
  (.block 0 0)

def right04Products : Products.Stage := ⟨8,right04patterns,0,right04slots⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
