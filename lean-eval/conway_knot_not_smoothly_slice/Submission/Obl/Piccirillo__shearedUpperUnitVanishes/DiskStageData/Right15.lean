-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right14

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right15Stage : Stage :=
  ⟨right14Reduced,right15Expanded,right15Reduced,right15Crossing,right15Layout,right15Chart,right15Cache,right15Forest,right15Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
