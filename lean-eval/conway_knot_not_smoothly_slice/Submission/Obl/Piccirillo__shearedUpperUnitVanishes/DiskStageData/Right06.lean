-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right06Stage : Stage :=
  ⟨right05Reduced,right06Expanded,right06Reduced,right06Crossing,right06Layout,right06Chart,right06Cache,right06Forest,right06Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
