-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left17To20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left17To20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left20

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left17ForestOK0 : audit (Forest.cachedPort left17Sides left17Forest left17Crossing left17Layout left17Cache) 0 96 = true := by decide +kernel

private theorem left17ForestOK96 : audit (Forest.cachedPort left17Sides left17Forest left17Crossing left17Layout left17Cache) 96 96 = true := by decide +kernel

private theorem left17ForestOK192 : audit (Forest.cachedPort left17Sides left17Forest left17Crossing left17Layout left17Cache) 192 60 = true := by decide +kernel

private theorem left17ForestOK0N192 : audit (Forest.cachedPort left17Sides left17Forest left17Crossing left17Layout left17Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left17ForestOK0 left17ForestOK96

private theorem left17ForestOK0N252 : audit (Forest.cachedPort left17Sides left17Forest left17Crossing left17Layout left17Cache) 0 252 = true :=
  @audit_join _ 0 192 60 left17ForestOK0N192 left17ForestOK192

theorem left17ForestOK : ∀ i < left17Cache.portBook.size, (Forest.checkPort left17Forest left17Crossing left17Layout left17Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left17SideChecked i hi)
    (audit_at left17ForestOK0N252 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left18ForestOK0 : audit (Forest.cachedPort left18Sides left18Forest left18Crossing left18Layout left18Cache) 0 96 = true := by decide +kernel

private theorem left18ForestOK96 : audit (Forest.cachedPort left18Sides left18Forest left18Crossing left18Layout left18Cache) 96 96 = true := by decide +kernel

private theorem left18ForestOK192 : audit (Forest.cachedPort left18Sides left18Forest left18Crossing left18Layout left18Cache) 192 60 = true := by decide +kernel

private theorem left18ForestOK0N192 : audit (Forest.cachedPort left18Sides left18Forest left18Crossing left18Layout left18Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left18ForestOK0 left18ForestOK96

private theorem left18ForestOK0N252 : audit (Forest.cachedPort left18Sides left18Forest left18Crossing left18Layout left18Cache) 0 252 = true :=
  @audit_join _ 0 192 60 left18ForestOK0N192 left18ForestOK192

theorem left18ForestOK : ∀ i < left18Cache.portBook.size, (Forest.checkPort left18Forest left18Crossing left18Layout left18Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left18SideChecked i hi)
    (audit_at left18ForestOK0N252 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left19ForestOK0 : audit (Forest.cachedPort left19Sides left19Forest left19Crossing left19Layout left19Cache) 0 96 = true := by decide +kernel

private theorem left19ForestOK96 : audit (Forest.cachedPort left19Sides left19Forest left19Crossing left19Layout left19Cache) 96 96 = true := by decide +kernel

private theorem left19ForestOK192 : audit (Forest.cachedPort left19Sides left19Forest left19Crossing left19Layout left19Cache) 192 60 = true := by decide +kernel

private theorem left19ForestOK0N192 : audit (Forest.cachedPort left19Sides left19Forest left19Crossing left19Layout left19Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left19ForestOK0 left19ForestOK96

private theorem left19ForestOK0N252 : audit (Forest.cachedPort left19Sides left19Forest left19Crossing left19Layout left19Cache) 0 252 = true :=
  @audit_join _ 0 192 60 left19ForestOK0N192 left19ForestOK192

theorem left19ForestOK : ∀ i < left19Cache.portBook.size, (Forest.checkPort left19Forest left19Crossing left19Layout left19Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left19SideChecked i hi)
    (audit_at left19ForestOK0N252 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left20ForestOK0 : audit (Forest.cachedPort left20Sides left20Forest left20Crossing left20Layout left20Cache) 0 96 = true := by decide +kernel

private theorem left20ForestOK96 : audit (Forest.cachedPort left20Sides left20Forest left20Crossing left20Layout left20Cache) 96 96 = true := by decide +kernel

private theorem left20ForestOK192 : audit (Forest.cachedPort left20Sides left20Forest left20Crossing left20Layout left20Cache) 192 70 = true := by decide +kernel

private theorem left20ForestOK0N192 : audit (Forest.cachedPort left20Sides left20Forest left20Crossing left20Layout left20Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left20ForestOK0 left20ForestOK96

private theorem left20ForestOK0N262 : audit (Forest.cachedPort left20Sides left20Forest left20Crossing left20Layout left20Cache) 0 262 = true :=
  @audit_join _ 0 192 70 left20ForestOK0N192 left20ForestOK192

theorem left20ForestOK : ∀ i < left20Cache.portBook.size, (Forest.checkPort left20Forest left20Crossing left20Layout left20Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left20SideChecked i hi)
    (audit_at left20ForestOK0N262 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
