-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left25Stage : Stage :=
  ⟨left24Reduced,left25Expanded,left25Reduced,left25Crossing,left25Layout,left25Chart,left25Cache,left25Forest,left25Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
