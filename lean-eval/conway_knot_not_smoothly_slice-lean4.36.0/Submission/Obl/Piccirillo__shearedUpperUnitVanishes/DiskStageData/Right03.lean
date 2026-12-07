-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right03Stage : Stage :=
  ⟨right02Reduced,right03Expanded,right03Reduced,right03Crossing,right03Layout,right03Chart,right03Cache,right03Forest,right03Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
