-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left17Stage : Stage :=
  ⟨left16Reduced,left17Expanded,left17Reduced,left17Crossing,left17Layout,left17Chart,left17Cache,left17Forest,left17Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
