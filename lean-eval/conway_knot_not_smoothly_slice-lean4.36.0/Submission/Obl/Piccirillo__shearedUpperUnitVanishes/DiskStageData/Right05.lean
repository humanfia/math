-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right05Stage : Stage :=
  ⟨right04Reduced,right05Expanded,right05Reduced,right05Crossing,right05Layout,right05Chart,right05Cache,right05Forest,right05Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
