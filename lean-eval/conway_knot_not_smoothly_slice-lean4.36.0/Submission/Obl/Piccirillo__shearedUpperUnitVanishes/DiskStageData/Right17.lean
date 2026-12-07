-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right16

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right17Stage : Stage :=
  ⟨right16Reduced,right17Expanded,right17Reduced,right17Crossing,right17Layout,right17Chart,right17Cache,right17Forest,right17Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
