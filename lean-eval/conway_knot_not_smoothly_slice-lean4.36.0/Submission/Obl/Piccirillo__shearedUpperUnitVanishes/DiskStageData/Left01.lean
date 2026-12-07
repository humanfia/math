-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left01

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left01Stage : Stage :=
  ⟨emptyDisk,left01Expanded,left01Reduced,left01Crossing,left01Layout,left01Chart,left01Cache,left01Forest,left01Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
