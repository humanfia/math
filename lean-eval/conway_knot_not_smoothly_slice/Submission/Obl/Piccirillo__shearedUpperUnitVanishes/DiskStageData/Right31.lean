-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right31Stage : Stage :=
  ⟨right30Reduced,right31Expanded,right31Reduced,right31Crossing,right31Layout,right31Chart,right31Cache,right31Forest,right31Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
