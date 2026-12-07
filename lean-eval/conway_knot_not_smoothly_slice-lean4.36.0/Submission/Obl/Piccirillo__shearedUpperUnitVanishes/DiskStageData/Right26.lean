-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right26Stage : Stage :=
  ⟨right25Reduced,right26Expanded,right26Reduced,right26Crossing,right26Layout,right26Chart,right26Cache,right26Forest,right26Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
