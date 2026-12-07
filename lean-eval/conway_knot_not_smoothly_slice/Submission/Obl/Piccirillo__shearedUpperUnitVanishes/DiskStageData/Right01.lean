-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right01.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right01
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right01

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right01.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right01Stage : Stage :=
  ⟨emptyDisk,right01Expanded,right01Reduced,right01Crossing,right01Layout,right01Chart,right01Cache,right01Forest,right01Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
