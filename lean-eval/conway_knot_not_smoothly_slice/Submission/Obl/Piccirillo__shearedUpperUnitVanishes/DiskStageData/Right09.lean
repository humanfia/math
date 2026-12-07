-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right08

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right09Stage : Stage :=
  ⟨right08Reduced,right09Expanded,right09Reduced,right09Crossing,right09Layout,right09Chart,right09Cache,right09Forest,right09Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
