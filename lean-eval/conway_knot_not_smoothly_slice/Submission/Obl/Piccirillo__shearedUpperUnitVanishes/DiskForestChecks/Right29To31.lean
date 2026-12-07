-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right29To31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right29To31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right31

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right29ForestOK0 : audit (Forest.cachedPort right29Sides right29Forest right29Crossing right29Layout right29Cache) 0 96 = true := by decide +kernel

private theorem right29ForestOK96 : audit (Forest.cachedPort right29Sides right29Forest right29Crossing right29Layout right29Cache) 96 96 = true := by decide +kernel

private theorem right29ForestOK192 : audit (Forest.cachedPort right29Sides right29Forest right29Crossing right29Layout right29Cache) 192 72 = true := by decide +kernel

private theorem right29ForestOK0N192 : audit (Forest.cachedPort right29Sides right29Forest right29Crossing right29Layout right29Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right29ForestOK0 right29ForestOK96

private theorem right29ForestOK0N264 : audit (Forest.cachedPort right29Sides right29Forest right29Crossing right29Layout right29Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right29ForestOK0N192 right29ForestOK192

theorem right29ForestOK : ∀ i < right29Cache.portBook.size, (Forest.checkPort right29Forest right29Crossing right29Layout right29Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right29SideChecked i hi)
    (audit_at right29ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right30ForestOK0 : audit (Forest.cachedPort right30Sides right30Forest right30Crossing right30Layout right30Cache) 0 96 = true := by decide +kernel

private theorem right30ForestOK96 : audit (Forest.cachedPort right30Sides right30Forest right30Crossing right30Layout right30Cache) 96 96 = true := by decide +kernel

private theorem right30ForestOK192 : audit (Forest.cachedPort right30Sides right30Forest right30Crossing right30Layout right30Cache) 192 72 = true := by decide +kernel

private theorem right30ForestOK0N192 : audit (Forest.cachedPort right30Sides right30Forest right30Crossing right30Layout right30Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right30ForestOK0 right30ForestOK96

private theorem right30ForestOK0N264 : audit (Forest.cachedPort right30Sides right30Forest right30Crossing right30Layout right30Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right30ForestOK0N192 right30ForestOK192

theorem right30ForestOK : ∀ i < right30Cache.portBook.size, (Forest.checkPort right30Forest right30Crossing right30Layout right30Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right30SideChecked i hi)
    (audit_at right30ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right31ForestOK0 : audit (Forest.cachedPort right31Sides right31Forest right31Crossing right31Layout right31Cache) 0 96 = true := by decide +kernel

private theorem right31ForestOK96 : audit (Forest.cachedPort right31Sides right31Forest right31Crossing right31Layout right31Cache) 96 96 = true := by decide +kernel

private theorem right31ForestOK192 : audit (Forest.cachedPort right31Sides right31Forest right31Crossing right31Layout right31Cache) 192 72 = true := by decide +kernel

private theorem right31ForestOK0N192 : audit (Forest.cachedPort right31Sides right31Forest right31Crossing right31Layout right31Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right31ForestOK0 right31ForestOK96

private theorem right31ForestOK0N264 : audit (Forest.cachedPort right31Sides right31Forest right31Crossing right31Layout right31Cache) 0 264 = true :=
  @audit_join _ 0 192 72 right31ForestOK0N192 right31ForestOK192

theorem right31ForestOK : ∀ i < right31Cache.portBook.size, (Forest.checkPort right31Forest right31Crossing right31Layout right31Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right31SideChecked i hi)
    (audit_at right31ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
