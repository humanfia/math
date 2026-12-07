-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right11.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right10

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right11Stage : Stage :=
  ⟨right10Reduced,right11Expanded,right11Reduced,right11Crossing,right11Layout,right11Chart,right11Cache,right11Forest,right11Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
