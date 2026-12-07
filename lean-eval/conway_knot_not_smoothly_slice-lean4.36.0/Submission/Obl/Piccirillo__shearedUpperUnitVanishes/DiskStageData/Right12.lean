-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskStageData/Right12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageStorage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right11

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskStageData/Right12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

def right12Stage : Stage :=
  ⟨right11Reduced,right12Expanded,right12Reduced,right12Crossing,right12Layout,right12Chart,right12Cache,right12Forest,right12Products⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
