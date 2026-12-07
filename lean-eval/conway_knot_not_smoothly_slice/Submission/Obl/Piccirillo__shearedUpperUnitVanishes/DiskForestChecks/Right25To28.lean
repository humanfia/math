-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right28

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right25ForestOK0 : audit (Forest.cachedPort right25Sides right25Forest right25Crossing right25Layout right25Cache) 0 96 = true := by decide +kernel

private theorem right25ForestOK96 : audit (Forest.cachedPort right25Sides right25Forest right25Crossing right25Layout right25Cache) 96 96 = true := by decide +kernel

private theorem right25ForestOK192 : audit (Forest.cachedPort right25Sides right25Forest right25Crossing right25Layout right25Cache) 192 72 = true := by decide +kernel

private theorem right25ForestOK0N192 : audit (Forest.cachedPort right25Sides right25Forest right25Crossing right25Layout right25Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right25ForestOK0 right25ForestOK96

private theorem right25ForestOK0N264 : audit (Forest.cachedPort right25Sides right25Forest right25Crossing right25Layout right25Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right25ForestOK0N192 right25ForestOK192

theorem right25ForestOK : ∀ i < right25Cache.portBook.size, (Forest.checkPort right25Forest right25Crossing right25Layout right25Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right25SideChecked i hi)
    (audit_at right25ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right26ForestOK0 : audit (Forest.cachedPort right26Sides right26Forest right26Crossing right26Layout right26Cache) 0 96 = true := by decide +kernel

private theorem right26ForestOK96 : audit (Forest.cachedPort right26Sides right26Forest right26Crossing right26Layout right26Cache) 96 96 = true := by decide +kernel

private theorem right26ForestOK192 : audit (Forest.cachedPort right26Sides right26Forest right26Crossing right26Layout right26Cache) 192 72 = true := by decide +kernel

private theorem right26ForestOK0N192 : audit (Forest.cachedPort right26Sides right26Forest right26Crossing right26Layout right26Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right26ForestOK0 right26ForestOK96

private theorem right26ForestOK0N264 : audit (Forest.cachedPort right26Sides right26Forest right26Crossing right26Layout right26Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right26ForestOK0N192 right26ForestOK192

theorem right26ForestOK : ∀ i < right26Cache.portBook.size, (Forest.checkPort right26Forest right26Crossing right26Layout right26Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right26SideChecked i hi)
    (audit_at right26ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right27ForestOK0 : audit (Forest.cachedPort right27Sides right27Forest right27Crossing right27Layout right27Cache) 0 96 = true := by decide +kernel

private theorem right27ForestOK96 : audit (Forest.cachedPort right27Sides right27Forest right27Crossing right27Layout right27Cache) 96 96 = true := by decide +kernel

private theorem right27ForestOK192 : audit (Forest.cachedPort right27Sides right27Forest right27Crossing right27Layout right27Cache) 192 72 = true := by decide +kernel

private theorem right27ForestOK0N192 : audit (Forest.cachedPort right27Sides right27Forest right27Crossing right27Layout right27Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right27ForestOK0 right27ForestOK96

private theorem right27ForestOK0N264 : audit (Forest.cachedPort right27Sides right27Forest right27Crossing right27Layout right27Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right27ForestOK0N192 right27ForestOK192

theorem right27ForestOK : ∀ i < right27Cache.portBook.size, (Forest.checkPort right27Forest right27Crossing right27Layout right27Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right27SideChecked i hi)
    (audit_at right27ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right28ForestOK0 : audit (Forest.cachedPort right28Sides right28Forest right28Crossing right28Layout right28Cache) 0 96 = true := by decide +kernel

private theorem right28ForestOK96 : audit (Forest.cachedPort right28Sides right28Forest right28Crossing right28Layout right28Cache) 96 96 = true := by decide +kernel

private theorem right28ForestOK192 : audit (Forest.cachedPort right28Sides right28Forest right28Crossing right28Layout right28Cache) 192 72 = true := by decide +kernel

private theorem right28ForestOK0N192 : audit (Forest.cachedPort right28Sides right28Forest right28Crossing right28Layout right28Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right28ForestOK0 right28ForestOK96

private theorem right28ForestOK0N264 : audit (Forest.cachedPort right28Sides right28Forest right28Crossing right28Layout right28Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right28ForestOK0N192 right28ForestOK192

theorem right28ForestOK : ∀ i < right28Cache.portBook.size, (Forest.checkPort right28Forest right28Crossing right28Layout right28Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right28SideChecked i hi)
    (audit_at right28ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
