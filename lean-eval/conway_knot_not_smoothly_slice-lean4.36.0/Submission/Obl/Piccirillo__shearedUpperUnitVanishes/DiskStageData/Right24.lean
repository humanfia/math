-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right24Stage : Stage :=
  ⟨right23Reduced,right24Expanded,right24Reduced,right24Crossing,right24Layout,right24Chart,right24Cache,right24Forest,right24Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
