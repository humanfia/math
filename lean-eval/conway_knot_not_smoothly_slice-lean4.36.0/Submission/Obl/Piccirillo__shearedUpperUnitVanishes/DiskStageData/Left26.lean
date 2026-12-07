-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left26Stage : Stage :=
  ⟨left25Reduced,left26Expanded,left26Reduced,left26Crossing,left26Layout,left26Chart,left26Cache,left26Forest,left26Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
