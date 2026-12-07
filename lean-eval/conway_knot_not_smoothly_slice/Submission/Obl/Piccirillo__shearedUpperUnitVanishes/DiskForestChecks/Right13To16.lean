-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right16

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right13ForestOK0 : audit (Forest.cachedPort right13Sides right13Forest right13Crossing right13Layout right13Cache) 0 74 = true := by decide +kernel

theorem right13ForestOK : ∀ i < right13Cache.portBook.size, (Forest.checkPort right13Forest right13Crossing right13Layout right13Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right13SideChecked i hi)
    (audit_at right13ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right14ForestOK0 : audit (Forest.cachedPort right14Sides right14Forest right14Crossing right14Layout right14Cache) 0 82 = true := by decide +kernel

theorem right14ForestOK : ∀ i < right14Cache.portBook.size, (Forest.checkPort right14Forest right14Crossing right14Layout right14Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right14SideChecked i hi)
    (audit_at right14ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right15ForestOK0 : audit (Forest.cachedPort right15Sides right15Forest right15Crossing right15Layout right15Cache) 0 84 = true := by decide +kernel

theorem right15ForestOK : ∀ i < right15Cache.portBook.size, (Forest.checkPort right15Forest right15Crossing right15Layout right15Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right15SideChecked i hi)
    (audit_at right15ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right16ForestOK0 : audit (Forest.cachedPort right16Sides right16Forest right16Crossing right16Layout right16Cache) 0 84 = true := by decide +kernel

theorem right16ForestOK : ∀ i < right16Cache.portBook.size, (Forest.checkPort right16Forest right16Crossing right16Layout right16Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right16SideChecked i hi)
    (audit_at right16ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
