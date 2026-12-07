-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left25To28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left25To28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left28

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left25ForestOK0 : audit (Forest.cachedPort left25Sides left25Forest left25Crossing left25Layout left25Cache) 0 96 = true := by decide +kernel

private theorem left25ForestOK96 : audit (Forest.cachedPort left25Sides left25Forest left25Crossing left25Layout left25Cache) 96 96 = true := by decide +kernel

private theorem left25ForestOK192 : audit (Forest.cachedPort left25Sides left25Forest left25Crossing left25Layout left25Cache) 192 72 = true := by decide +kernel

private theorem left25ForestOK0N192 : audit (Forest.cachedPort left25Sides left25Forest left25Crossing left25Layout left25Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left25ForestOK0 left25ForestOK96

private theorem left25ForestOK0N264 : audit (Forest.cachedPort left25Sides left25Forest left25Crossing left25Layout left25Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left25ForestOK0N192 left25ForestOK192

theorem left25ForestOK : ∀ i < left25Cache.portBook.size, (Forest.checkPort left25Forest left25Crossing left25Layout left25Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left25SideChecked i hi)
    (audit_at left25ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left26ForestOK0 : audit (Forest.cachedPort left26Sides left26Forest left26Crossing left26Layout left26Cache) 0 96 = true := by decide +kernel

private theorem left26ForestOK96 : audit (Forest.cachedPort left26Sides left26Forest left26Crossing left26Layout left26Cache) 96 96 = true := by decide +kernel

private theorem left26ForestOK192 : audit (Forest.cachedPort left26Sides left26Forest left26Crossing left26Layout left26Cache) 192 72 = true := by decide +kernel

private theorem left26ForestOK0N192 : audit (Forest.cachedPort left26Sides left26Forest left26Crossing left26Layout left26Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left26ForestOK0 left26ForestOK96

private theorem left26ForestOK0N264 : audit (Forest.cachedPort left26Sides left26Forest left26Crossing left26Layout left26Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left26ForestOK0N192 left26ForestOK192

theorem left26ForestOK : ∀ i < left26Cache.portBook.size, (Forest.checkPort left26Forest left26Crossing left26Layout left26Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left26SideChecked i hi)
    (audit_at left26ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left27ForestOK0 : audit (Forest.cachedPort left27Sides left27Forest left27Crossing left27Layout left27Cache) 0 96 = true := by decide +kernel

private theorem left27ForestOK96 : audit (Forest.cachedPort left27Sides left27Forest left27Crossing left27Layout left27Cache) 96 96 = true := by decide +kernel

private theorem left27ForestOK192 : audit (Forest.cachedPort left27Sides left27Forest left27Crossing left27Layout left27Cache) 192 72 = true := by decide +kernel

private theorem left27ForestOK0N192 : audit (Forest.cachedPort left27Sides left27Forest left27Crossing left27Layout left27Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left27ForestOK0 left27ForestOK96

private theorem left27ForestOK0N264 : audit (Forest.cachedPort left27Sides left27Forest left27Crossing left27Layout left27Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left27ForestOK0N192 left27ForestOK192

theorem left27ForestOK : ∀ i < left27Cache.portBook.size, (Forest.checkPort left27Forest left27Crossing left27Layout left27Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left27SideChecked i hi)
    (audit_at left27ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left28ForestOK0 : audit (Forest.cachedPort left28Sides left28Forest left28Crossing left28Layout left28Cache) 0 96 = true := by decide +kernel

private theorem left28ForestOK96 : audit (Forest.cachedPort left28Sides left28Forest left28Crossing left28Layout left28Cache) 96 96 = true := by decide +kernel

private theorem left28ForestOK192 : audit (Forest.cachedPort left28Sides left28Forest left28Crossing left28Layout left28Cache) 192 72 = true := by decide +kernel

private theorem left28ForestOK0N192 : audit (Forest.cachedPort left28Sides left28Forest left28Crossing left28Layout left28Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left28ForestOK0 left28ForestOK96

private theorem left28ForestOK0N264 : audit (Forest.cachedPort left28Sides left28Forest left28Crossing left28Layout left28Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left28ForestOK0N192 left28ForestOK192

theorem left28ForestOK : ∀ i < left28Cache.portBook.size, (Forest.checkPort left28Forest left28Crossing left28Layout left28Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left28SideChecked i hi)
    (audit_at left28ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
