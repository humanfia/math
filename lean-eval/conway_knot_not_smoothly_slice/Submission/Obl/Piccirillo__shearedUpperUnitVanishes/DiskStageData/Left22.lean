-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left22Stage : Stage :=
  ⟨left21Reduced,left22Expanded,left22Reduced,left22Crossing,left22Layout,left22Chart,left22Cache,left22Forest,left22Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
