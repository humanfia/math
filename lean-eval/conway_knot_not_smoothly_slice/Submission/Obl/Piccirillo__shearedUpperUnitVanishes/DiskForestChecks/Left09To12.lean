-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left09To12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left09
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left09To12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left10
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left11
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left12

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left09ForestOK0 : audit (Forest.cachedPort left09Sides left09Forest left09Crossing left09Layout left09Cache) 0 52 = true := by decide +kernel

theorem left09ForestOK : ∀ i < left09Cache.portBook.size, (Forest.checkPort left09Forest left09Crossing left09Layout left09Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left09SideChecked i hi)
    (audit_at left09ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left10ForestOK0 : audit (Forest.cachedPort left10Sides left10Forest left10Crossing left10Layout left10Cache) 0 72 = true := by decide +kernel

theorem left10ForestOK : ∀ i < left10Cache.portBook.size, (Forest.checkPort left10Forest left10Crossing left10Layout left10Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left10SideChecked i hi)
    (audit_at left10ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left11.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left11ForestOK0 : audit (Forest.cachedPort left11Sides left11Forest left11Crossing left11Layout left11Cache) 0 80 = true := by decide +kernel

theorem left11ForestOK : ∀ i < left11Cache.portBook.size, (Forest.checkPort left11Forest left11Crossing left11Layout left11Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left11SideChecked i hi)
    (audit_at left11ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left12ForestOK0 : audit (Forest.cachedPort left12Sides left12Forest left12Crossing left12Layout left12Cache) 0 82 = true := by decide +kernel

theorem left12ForestOK : ∀ i < left12Cache.portBook.size, (Forest.checkPort left12Forest left12Crossing left12Layout left12Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left12SideChecked i hi)
    (audit_at left12ForestOK0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
