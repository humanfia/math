-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left28Stage : Stage :=
  ⟨left27Reduced,left28Expanded,left28Reduced,left28Crossing,left28Layout,left28Chart,left28Cache,left28Forest,left28Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
