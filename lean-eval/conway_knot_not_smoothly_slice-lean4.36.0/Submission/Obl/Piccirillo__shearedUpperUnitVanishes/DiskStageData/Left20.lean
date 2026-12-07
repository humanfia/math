-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left20Stage : Stage :=
  ⟨left19Reduced,left20Expanded,left20Reduced,left20Crossing,left20Layout,left20Chart,left20Cache,left20Forest,left20Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
