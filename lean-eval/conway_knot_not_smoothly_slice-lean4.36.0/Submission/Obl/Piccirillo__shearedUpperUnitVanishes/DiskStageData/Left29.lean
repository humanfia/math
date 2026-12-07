-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left29Stage : Stage :=
  ⟨left28Reduced,left29Expanded,left29Reduced,left29Crossing,left29Layout,left29Chart,left29Cache,left29Forest,left29Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
