-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left15Stage : Stage :=
  ⟨left14Reduced,left15Expanded,left15Reduced,left15Crossing,left15Layout,left15Chart,left15Cache,left15Forest,left15Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
