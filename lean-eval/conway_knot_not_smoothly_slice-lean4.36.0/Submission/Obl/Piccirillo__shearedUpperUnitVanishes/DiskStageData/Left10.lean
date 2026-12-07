-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left09

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left10Stage : Stage :=
  ⟨left09Reduced,left10Expanded,left10Reduced,left10Crossing,left10Layout,left10Chart,left10Cache,left10Forest,left10Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
