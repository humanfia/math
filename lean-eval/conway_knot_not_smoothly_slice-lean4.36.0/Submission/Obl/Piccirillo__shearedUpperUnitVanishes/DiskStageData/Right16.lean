-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right15

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right16Stage : Stage :=
  ⟨right15Reduced,right16Expanded,right16Reduced,right16Crossing,right16Layout,right16Chart,right16Cache,right16Forest,right16Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
