-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right20Stage : Stage :=
  ⟨right19Reduced,right20Expanded,right20Reduced,right20Crossing,right20Layout,right20Chart,right20Cache,right20Forest,right20Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
