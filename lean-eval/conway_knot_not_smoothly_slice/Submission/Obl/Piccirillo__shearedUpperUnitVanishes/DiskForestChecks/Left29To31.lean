-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left31

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left29ForestOK0 : audit (Forest.cachedPort left29Sides left29Forest left29Crossing left29Layout left29Cache) 0 96 = true := by decide +kernel

private theorem left29ForestOK96 : audit (Forest.cachedPort left29Sides left29Forest left29Crossing left29Layout left29Cache) 96 96 = true := by decide +kernel

private theorem left29ForestOK192 : audit (Forest.cachedPort left29Sides left29Forest left29Crossing left29Layout left29Cache) 192 72 = true := by decide +kernel

private theorem left29ForestOK0N192 : audit (Forest.cachedPort left29Sides left29Forest left29Crossing left29Layout left29Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left29ForestOK0 left29ForestOK96

private theorem left29ForestOK0N264 : audit (Forest.cachedPort left29Sides left29Forest left29Crossing left29Layout left29Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left29ForestOK0N192 left29ForestOK192

theorem left29ForestOK : ∀ i < left29Cache.portBook.size, (Forest.checkPort left29Forest left29Crossing left29Layout left29Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left29SideChecked i hi)
    (audit_at left29ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left30ForestOK0 : audit (Forest.cachedPort left30Sides left30Forest left30Crossing left30Layout left30Cache) 0 96 = true := by decide +kernel

private theorem left30ForestOK96 : audit (Forest.cachedPort left30Sides left30Forest left30Crossing left30Layout left30Cache) 96 96 = true := by decide +kernel

private theorem left30ForestOK192 : audit (Forest.cachedPort left30Sides left30Forest left30Crossing left30Layout left30Cache) 192 72 = true := by decide +kernel

private theorem left30ForestOK0N192 : audit (Forest.cachedPort left30Sides left30Forest left30Crossing left30Layout left30Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left30ForestOK0 left30ForestOK96

private theorem left30ForestOK0N264 : audit (Forest.cachedPort left30Sides left30Forest left30Crossing left30Layout left30Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left30ForestOK0N192 left30ForestOK192

theorem left30ForestOK : ∀ i < left30Cache.portBook.size, (Forest.checkPort left30Forest left30Crossing left30Layout left30Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left30SideChecked i hi)
    (audit_at left30ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left31ForestOK0 : audit (Forest.cachedPort left31Sides left31Forest left31Crossing left31Layout left31Cache) 0 96 = true := by decide +kernel

private theorem left31ForestOK96 : audit (Forest.cachedPort left31Sides left31Forest left31Crossing left31Layout left31Cache) 96 96 = true := by decide +kernel

private theorem left31ForestOK192 : audit (Forest.cachedPort left31Sides left31Forest left31Crossing left31Layout left31Cache) 192 72 = true := by decide +kernel

private theorem left31ForestOK0N192 : audit (Forest.cachedPort left31Sides left31Forest left31Crossing left31Layout left31Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left31ForestOK0 left31ForestOK96

private theorem left31ForestOK0N264 : audit (Forest.cachedPort left31Sides left31Forest left31Crossing left31Layout left31Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left31ForestOK0N192 left31ForestOK192

theorem left31ForestOK : ∀ i < left31Cache.portBook.size, (Forest.checkPort left31Forest left31Crossing left31Layout left31Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left31SideChecked i hi)
    (audit_at left31ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
