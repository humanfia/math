-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left14Stage : Stage :=
  ⟨left13Reduced,left14Expanded,left14Reduced,left14Crossing,left14Layout,left14Chart,left14Cache,left14Forest,left14Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
