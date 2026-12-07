-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left01

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left02Stage : Stage :=
  ⟨left01Reduced,left02Expanded,left02Reduced,left02Crossing,left02Layout,left02Chart,left02Cache,left02Forest,left02Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
