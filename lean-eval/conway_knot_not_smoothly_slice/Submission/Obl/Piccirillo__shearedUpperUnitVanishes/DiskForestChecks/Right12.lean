-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right12

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right12ForestOK0 : audit (Forest.cachedPort right12Sides right12Forest right12Crossing right12Layout right12Cache) 0 56 = true := by decide +kernel

theorem right12ForestOK : ∀ i < right12Cache.portBook.size, (Forest.checkPort right12Forest right12Crossing right12Layout right12Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right12SideChecked i hi)
    (audit_at right12ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
