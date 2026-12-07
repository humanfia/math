-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left18Stage : Stage :=
  ⟨left17Reduced,left18Expanded,left18Reduced,left18Crossing,left18Layout,left18Chart,left18Cache,left18Forest,left18Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
