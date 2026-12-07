-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right28Stage : Stage :=
  ⟨right27Reduced,right28Expanded,right28Reduced,right28Crossing,right28Layout,right28Chart,right28Cache,right28Forest,right28Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
