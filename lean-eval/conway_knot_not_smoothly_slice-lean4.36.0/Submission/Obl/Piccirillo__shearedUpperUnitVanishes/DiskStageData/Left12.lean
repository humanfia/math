-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Left12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left11

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def left12Stage : Stage :=
  ⟨left11Reduced,left12Expanded,left12Reduced,left12Crossing,left12Layout,left12Chart,left12Cache,left12Forest,left12Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
