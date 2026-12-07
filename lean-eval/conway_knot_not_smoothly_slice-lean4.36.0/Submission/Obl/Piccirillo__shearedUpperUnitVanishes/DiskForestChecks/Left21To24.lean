-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Left21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Left21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Left24

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left21ForestOK0 : audit (Forest.cachedPort left21Sides left21Forest left21Crossing left21Layout left21Cache) 0 96 = true := by decide +kernel

private theorem left21ForestOK96 : audit (Forest.cachedPort left21Sides left21Forest left21Crossing left21Layout left21Cache) 96 96 = true := by decide +kernel

private theorem left21ForestOK192 : audit (Forest.cachedPort left21Sides left21Forest left21Crossing left21Layout left21Cache) 192 70 = true := by decide +kernel

private theorem left21ForestOK0N192 : audit (Forest.cachedPort left21Sides left21Forest left21Crossing left21Layout left21Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left21ForestOK0 left21ForestOK96

private theorem left21ForestOK0N262 : audit (Forest.cachedPort left21Sides left21Forest left21Crossing left21Layout left21Cache) 0 262 = true :=
  @audit_join _ 0 192 70 left21ForestOK0N192 left21ForestOK192

theorem left21ForestOK : ∀ i < left21Cache.portBook.size, (Forest.checkPort left21Forest left21Crossing left21Layout left21Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left21SideChecked i hi)
    (audit_at left21ForestOK0N262 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left22ForestOK0 : audit (Forest.cachedPort left22Sides left22Forest left22Crossing left22Layout left22Cache) 0 96 = true := by decide +kernel

private theorem left22ForestOK96 : audit (Forest.cachedPort left22Sides left22Forest left22Crossing left22Layout left22Cache) 96 96 = true := by decide +kernel

private theorem left22ForestOK192 : audit (Forest.cachedPort left22Sides left22Forest left22Crossing left22Layout left22Cache) 192 72 = true := by decide +kernel

private theorem left22ForestOK0N192 : audit (Forest.cachedPort left22Sides left22Forest left22Crossing left22Layout left22Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left22ForestOK0 left22ForestOK96

private theorem left22ForestOK0N264 : audit (Forest.cachedPort left22Sides left22Forest left22Crossing left22Layout left22Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left22ForestOK0N192 left22ForestOK192

theorem left22ForestOK : ∀ i < left22Cache.portBook.size, (Forest.checkPort left22Forest left22Crossing left22Layout left22Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left22SideChecked i hi)
    (audit_at left22ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left23ForestOK0 : audit (Forest.cachedPort left23Sides left23Forest left23Crossing left23Layout left23Cache) 0 96 = true := by decide +kernel

private theorem left23ForestOK96 : audit (Forest.cachedPort left23Sides left23Forest left23Crossing left23Layout left23Cache) 96 96 = true := by decide +kernel

private theorem left23ForestOK192 : audit (Forest.cachedPort left23Sides left23Forest left23Crossing left23Layout left23Cache) 192 72 = true := by decide +kernel

private theorem left23ForestOK0N192 : audit (Forest.cachedPort left23Sides left23Forest left23Crossing left23Layout left23Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left23ForestOK0 left23ForestOK96

private theorem left23ForestOK0N264 : audit (Forest.cachedPort left23Sides left23Forest left23Crossing left23Layout left23Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left23ForestOK0N192 left23ForestOK192

theorem left23ForestOK : ∀ i < left23Cache.portBook.size, (Forest.checkPort left23Forest left23Crossing left23Layout left23Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left23SideChecked i hi)
    (audit_at left23ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem left24ForestOK0 : audit (Forest.cachedPort left24Sides left24Forest left24Crossing left24Layout left24Cache) 0 96 = true := by decide +kernel

private theorem left24ForestOK96 : audit (Forest.cachedPort left24Sides left24Forest left24Crossing left24Layout left24Cache) 96 96 = true := by decide +kernel

private theorem left24ForestOK192 : audit (Forest.cachedPort left24Sides left24Forest left24Crossing left24Layout left24Cache) 192 72 = true := by decide +kernel

private theorem left24ForestOK0N192 : audit (Forest.cachedPort left24Sides left24Forest left24Crossing left24Layout left24Cache) 0 192 = true :=
  @audit_join _ 0 96 96 left24ForestOK0 left24ForestOK96

private theorem left24ForestOK0N264 : audit (Forest.cachedPort left24Sides left24Forest left24Crossing left24Layout left24Cache) 0 264 = true :=
  @audit_join _ 0 192 72 left24ForestOK0N192 left24ForestOK192

theorem left24ForestOK : ∀ i < left24Cache.portBook.size, (Forest.checkPort left24Forest left24Crossing left24Layout left24Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (left24SideChecked i hi)
    (audit_at left24ForestOK0N264 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
