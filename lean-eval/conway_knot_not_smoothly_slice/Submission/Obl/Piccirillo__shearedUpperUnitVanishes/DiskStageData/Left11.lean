-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left10

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left11Stage : Stage :=
  ⟨left10Reduced,left11Expanded,left11Reduced,left11Crossing,left11Layout,left11Chart,left11Cache,left11Forest,left11Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
