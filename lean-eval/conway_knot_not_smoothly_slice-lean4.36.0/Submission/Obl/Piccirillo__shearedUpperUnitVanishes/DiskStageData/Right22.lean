-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right22Stage : Stage :=
  ⟨right21Reduced,right22Expanded,right22Reduced,right22Crossing,right22Layout,right22Chart,right22Cache,right22Forest,right22Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
