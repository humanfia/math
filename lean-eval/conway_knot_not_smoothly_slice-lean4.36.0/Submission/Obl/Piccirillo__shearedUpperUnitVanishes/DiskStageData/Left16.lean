-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left16Stage : Stage :=
  ⟨left15Reduced,left16Expanded,left16Reduced,left16Crossing,left16Layout,left16Chart,left16Cache,left16Forest,left16Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
