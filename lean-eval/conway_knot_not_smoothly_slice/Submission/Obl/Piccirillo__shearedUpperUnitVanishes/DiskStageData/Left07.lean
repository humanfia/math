-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left07Stage : Stage :=
  ⟨left06Reduced,left07Expanded,left07Reduced,left07Crossing,left07Layout,left07Chart,left07Cache,left07Forest,left07Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
