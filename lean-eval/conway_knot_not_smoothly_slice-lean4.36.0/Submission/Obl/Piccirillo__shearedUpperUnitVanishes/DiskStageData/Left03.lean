-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left03Stage : Stage :=
  ⟨left02Reduced,left03Expanded,left03Reduced,left03Crossing,left03Layout,left03Chart,left03Cache,left03Forest,left03Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
