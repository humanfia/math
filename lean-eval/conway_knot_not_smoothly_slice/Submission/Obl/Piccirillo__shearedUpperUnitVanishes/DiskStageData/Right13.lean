-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right13Stage : Stage :=
  ⟨right12Reduced,right13Expanded,right13Reduced,right13Crossing,right13Layout,right13Chart,right13Cache,right13Forest,right13Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
