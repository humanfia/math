-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right02.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right02
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right01

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right02.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right02Stage : Stage :=
  ⟨right01Reduced,right02Expanded,right02Reduced,right02Crossing,right02Layout,right02Chart,right02Cache,right02Forest,right02Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
