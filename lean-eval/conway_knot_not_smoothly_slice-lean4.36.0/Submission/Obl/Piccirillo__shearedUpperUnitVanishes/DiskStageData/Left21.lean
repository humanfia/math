-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left21Stage : Stage :=
  ⟨left20Reduced,left21Expanded,left21Reduced,left21Crossing,left21Layout,left21Chart,left21Cache,left21Forest,left21Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
