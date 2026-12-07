-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left13Stage : Stage :=
  ⟨left12Reduced,left13Expanded,left13Reduced,left13Crossing,left13Layout,left13Chart,left13Cache,left13Forest,left13Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
