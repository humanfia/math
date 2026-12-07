-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left03

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left04Stage : Stage :=
  ⟨left03Reduced,left04Expanded,left04Reduced,left04Crossing,left04Layout,left04Chart,left04Cache,left04Forest,left04Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
