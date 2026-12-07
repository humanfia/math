-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right10Stage : Stage :=
  ⟨right09Reduced,right10Expanded,right10Reduced,right10Crossing,right10Layout,right10Chart,right10Cache,right10Forest,right10Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
