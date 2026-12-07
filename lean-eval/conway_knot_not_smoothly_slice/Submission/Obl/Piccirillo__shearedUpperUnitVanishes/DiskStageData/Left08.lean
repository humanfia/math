-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left08Stage : Stage :=
  ⟨left07Reduced,left08Expanded,left08Reduced,left08Crossing,left08Layout,left08Chart,left08Cache,left08Forest,left08Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
