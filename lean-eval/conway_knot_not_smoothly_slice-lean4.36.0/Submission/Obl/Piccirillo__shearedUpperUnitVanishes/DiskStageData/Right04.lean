-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right04
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right03

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right04.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right04Stage : Stage :=
  ⟨right03Reduced,right04Expanded,right04Reduced,right04Crossing,right04Layout,right04Chart,right04Cache,right04Forest,right04Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
