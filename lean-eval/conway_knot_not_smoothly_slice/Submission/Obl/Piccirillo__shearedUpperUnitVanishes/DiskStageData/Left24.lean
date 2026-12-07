-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left24Stage : Stage :=
  ⟨left23Reduced,left24Expanded,left24Reduced,left24Crossing,left24Layout,left24Chart,left24Cache,left24Forest,left24Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
