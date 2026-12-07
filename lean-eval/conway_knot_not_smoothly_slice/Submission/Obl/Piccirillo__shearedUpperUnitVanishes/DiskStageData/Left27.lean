-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left27Stage : Stage :=
  ⟨left26Reduced,left27Expanded,left27Reduced,left27Crossing,left27Layout,left27Chart,left27Cache,left27Forest,left27Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
