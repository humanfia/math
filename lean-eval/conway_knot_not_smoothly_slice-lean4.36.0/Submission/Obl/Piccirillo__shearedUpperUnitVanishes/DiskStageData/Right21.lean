-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right21Stage : Stage :=
  ⟨right20Reduced,right21Expanded,right21Reduced,right21Crossing,right21Layout,right21Chart,right21Cache,right21Forest,right21Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
