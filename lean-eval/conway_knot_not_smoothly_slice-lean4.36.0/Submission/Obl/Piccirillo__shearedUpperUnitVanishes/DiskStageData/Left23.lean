-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left23Stage : Stage :=
  ⟨left22Reduced,left23Expanded,left23Reduced,left23Crossing,left23Layout,left23Chart,left23Cache,left23Forest,left23Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
