-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left19Stage : Stage :=
  ⟨left18Reduced,left19Expanded,left19Reduced,left19Crossing,left19Layout,left19Chart,left19Cache,left19Forest,left19Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
