-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right25Stage : Stage :=
  ⟨right24Reduced,right25Expanded,right25Reduced,right25Crossing,right25Layout,right25Chart,right25Cache,right25Forest,right25Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
