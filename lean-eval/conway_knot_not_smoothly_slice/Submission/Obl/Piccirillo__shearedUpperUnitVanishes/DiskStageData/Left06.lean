-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left06
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left05

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left06Stage : Stage :=
  ⟨left05Reduced,left06Expanded,left06Reduced,left06Crossing,left06Layout,left06Chart,left06Cache,left06Forest,left06Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
