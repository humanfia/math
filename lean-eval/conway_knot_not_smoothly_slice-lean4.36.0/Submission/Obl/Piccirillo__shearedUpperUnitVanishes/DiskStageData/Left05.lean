-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left05Stage : Stage :=
  ⟨left04Reduced,left05Expanded,left05Reduced,left05Crossing,left05Layout,left05Chart,left05Cache,left05Forest,left05Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
