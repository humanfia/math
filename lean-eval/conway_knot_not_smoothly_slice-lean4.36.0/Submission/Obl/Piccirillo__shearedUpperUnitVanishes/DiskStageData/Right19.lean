-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right18

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right19Stage : Stage :=
  ⟨right18Reduced,right19Expanded,right19Reduced,right19Crossing,right19Layout,right19Chart,right19Cache,right19Forest,right19Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
