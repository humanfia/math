-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left08

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left09Stage : Stage :=
  ⟨left08Reduced,left09Expanded,left09Reduced,left09Crossing,left09Layout,left09Chart,left09Cache,left09Forest,left09Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
