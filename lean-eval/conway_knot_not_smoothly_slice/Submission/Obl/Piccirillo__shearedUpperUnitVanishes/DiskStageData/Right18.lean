-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right17

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right18Stage : Stage :=
  ⟨right17Reduced,right18Expanded,right18Reduced,right18Crossing,right18Layout,right18Chart,right18Cache,right18Forest,right18Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
