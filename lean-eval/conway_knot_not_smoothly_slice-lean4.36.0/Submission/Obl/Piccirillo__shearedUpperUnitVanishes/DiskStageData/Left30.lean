-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left30Stage : Stage :=
  ⟨left29Reduced,left30Expanded,left30Reduced,left30Crossing,left30Layout,left30Chart,left30Cache,left30Forest,left30Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
