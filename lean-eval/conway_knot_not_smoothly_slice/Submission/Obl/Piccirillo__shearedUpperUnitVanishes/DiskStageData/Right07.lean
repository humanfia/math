-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right07Stage : Stage :=
  ⟨right06Reduced,right07Expanded,right07Reduced,right07Crossing,right07Layout,right07Chart,right07Cache,right07Forest,right07Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
