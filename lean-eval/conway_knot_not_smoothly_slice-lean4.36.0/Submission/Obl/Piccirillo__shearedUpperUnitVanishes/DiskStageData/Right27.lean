-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right27Stage : Stage :=
  ⟨right26Reduced,right27Expanded,right27Reduced,right27Crossing,right27Layout,right27Chart,right27Cache,right27Forest,right27Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
