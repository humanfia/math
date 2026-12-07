-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right08Stage : Stage :=
  ⟨right07Reduced,right08Expanded,right08Reduced,right08Crossing,right08Layout,right08Chart,right08Cache,right08Forest,right08Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
