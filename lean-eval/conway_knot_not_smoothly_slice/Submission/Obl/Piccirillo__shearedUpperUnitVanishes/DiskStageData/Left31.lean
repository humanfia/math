-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left31Stage : Stage :=
  ⟨left30Reduced,left31Expanded,left31Reduced,left31Crossing,left31Layout,left31Chart,left31Cache,left31Forest,left31Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
