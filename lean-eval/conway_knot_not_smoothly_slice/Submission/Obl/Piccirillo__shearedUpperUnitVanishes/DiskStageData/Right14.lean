-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right13

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right14Stage : Stage :=
  ⟨right13Reduced,right14Expanded,right14Reduced,right14Crossing,right14Layout,right14Chart,right14Cache,right14Forest,right14Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
