-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right29Stage : Stage :=
  ⟨right28Reduced,right29Expanded,right29Reduced,right29Crossing,right29Layout,right29Chart,right29Cache,right29Forest,right29Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
