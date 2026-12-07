-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right23Stage : Stage :=
  ⟨right22Reduced,right23Expanded,right23Reduced,right23Crossing,right23Layout,right23Chart,right23Cache,right23Forest,right23Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
