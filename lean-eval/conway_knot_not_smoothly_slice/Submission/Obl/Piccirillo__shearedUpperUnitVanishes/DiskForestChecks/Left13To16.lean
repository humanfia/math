-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left13To16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left13To16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left16

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left13ForestOK0 : audit (Forest.cachedPort left13Sides left13Forest left13Crossing left13Layout left13Cache) 0 96 = true := by decide +kernel

private theorem left13ForestOK96 : audit (Forest.cachedPort left13Sides left13Forest left13Crossing left13Layout left13Cache) 96 68 = true := by decide +kernel

private theorem left13ForestOK0N164 : audit (Forest.cachedPort left13Sides left13Forest left13Crossing left13Layout left13Cache) 0 164 = true :=
  @audit_join _ 0 96 68 left13ForestOK0 left13ForestOK96

theorem left13ForestOK : ∀ i < left13Cache.portBook.size, (Forest.checkPort left13Forest left13Crossing left13Layout left13Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left13SideChecked i hi)
    (audit_at left13ForestOK0N164 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left14ForestOK0 : audit (Forest.cachedPort left14Sides left14Forest left14Crossing left14Layout left14Cache) 0 96 = true := by decide +kernel

private theorem left14ForestOK96 : audit (Forest.cachedPort left14Sides left14Forest left14Crossing left14Layout left14Cache) 96 96 = true := by decide +kernel

private theorem left14ForestOK192 : audit (Forest.cachedPort left14Sides left14Forest left14Crossing left14Layout left14Cache) 192 30 = true := by decide +kernel

private theorem left14ForestOK0N192 : audit (Forest.cachedPort left14Sides left14Forest left14Crossing left14Layout left14Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left14ForestOK0 left14ForestOK96

private theorem left14ForestOK0N222 : audit (Forest.cachedPort left14Sides left14Forest left14Crossing left14Layout left14Cache) 0 222 = true :=
  @audit_join _ 0 192 30 left14ForestOK0N192 left14ForestOK192

theorem left14ForestOK : ∀ i < left14Cache.portBook.size, (Forest.checkPort left14Forest left14Crossing left14Layout left14Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left14SideChecked i hi)
    (audit_at left14ForestOK0N222 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left15ForestOK0 : audit (Forest.cachedPort left15Sides left15Forest left15Crossing left15Layout left15Cache) 0 96 = true := by decide +kernel

private theorem left15ForestOK96 : audit (Forest.cachedPort left15Sides left15Forest left15Crossing left15Layout left15Cache) 96 96 = true := by decide +kernel

private theorem left15ForestOK192 : audit (Forest.cachedPort left15Sides left15Forest left15Crossing left15Layout left15Cache) 192 32 = true := by decide +kernel

private theorem left15ForestOK0N192 : audit (Forest.cachedPort left15Sides left15Forest left15Crossing left15Layout left15Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left15ForestOK0 left15ForestOK96

private theorem left15ForestOK0N224 : audit (Forest.cachedPort left15Sides left15Forest left15Crossing left15Layout left15Cache) 0 224 = true :=
  @audit_join _ 0 192 32 left15ForestOK0N192 left15ForestOK192

theorem left15ForestOK : ∀ i < left15Cache.portBook.size, (Forest.checkPort left15Forest left15Crossing left15Layout left15Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left15SideChecked i hi)
    (audit_at left15ForestOK0N224 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left16ForestOK0 : audit (Forest.cachedPort left16Sides left16Forest left16Crossing left16Layout left16Cache) 0 96 = true := by decide +kernel

private theorem left16ForestOK96 : audit (Forest.cachedPort left16Sides left16Forest left16Crossing left16Layout left16Cache) 96 96 = true := by decide +kernel

private theorem left16ForestOK192 : audit (Forest.cachedPort left16Sides left16Forest left16Crossing left16Layout left16Cache) 192 60 = true := by decide +kernel

private theorem left16ForestOK0N192 : audit (Forest.cachedPort left16Sides left16Forest left16Crossing left16Layout left16Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left16ForestOK0 left16ForestOK96

private theorem left16ForestOK0N252 : audit (Forest.cachedPort left16Sides left16Forest left16Crossing left16Layout left16Cache) 0 252 = true :=
  @audit_join _ 0 192 60 left16ForestOK0N192 left16ForestOK192

theorem left16ForestOK : ∀ i < left16Cache.portBook.size, (Forest.checkPort left16Forest left16Crossing left16Layout left16Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left16SideChecked i hi)
    (audit_at left16ForestOK0N252 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
