-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right30Stage : Stage :=
  ⟨right29Reduced,right30Expanded,right30Reduced,right30Crossing,right30Layout,right30Chart,right30Cache,right30Forest,right30Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
