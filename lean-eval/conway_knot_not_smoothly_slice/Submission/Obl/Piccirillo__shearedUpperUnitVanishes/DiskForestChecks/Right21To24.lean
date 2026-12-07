-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestChecks/Right21To24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCachedForest
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeStages.Sides.Right21To24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestData.Right24

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right21ForestOK0 : audit (Forest.cachedPort right21Sides right21Forest right21Crossing right21Layout right21Cache) 0 96 = true := by decide +kernel

private theorem right21ForestOK96 : audit (Forest.cachedPort right21Sides right21Forest right21Crossing right21Layout right21Cache) 96 72 = true := by decide +kernel

private theorem right21ForestOK0N168 : audit (Forest.cachedPort right21Sides right21Forest right21Crossing right21Layout right21Cache) 0 168 = true :=
  @audit_join _ 0 96 72 right21ForestOK0 right21ForestOK96

theorem right21ForestOK : ∀ i < right21Cache.portBook.size, (Forest.checkPort right21Forest right21Crossing right21Layout right21Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right21SideChecked i hi)
    (audit_at right21ForestOK0N168 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right22ForestOK0 : audit (Forest.cachedPort right22Sides right22Forest right22Crossing right22Layout right22Cache) 0 96 = true := by decide +kernel

private theorem right22ForestOK96 : audit (Forest.cachedPort right22Sides right22Forest right22Crossing right22Layout right22Cache) 96 96 = true := by decide +kernel

private theorem right22ForestOK192 : audit (Forest.cachedPort right22Sides right22Forest right22Crossing right22Layout right22Cache) 192 32 = true := by decide +kernel

private theorem right22ForestOK0N192 : audit (Forest.cachedPort right22Sides right22Forest right22Crossing right22Layout right22Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right22ForestOK0 right22ForestOK96

private theorem right22ForestOK0N224 : audit (Forest.cachedPort right22Sides right22Forest right22Crossing right22Layout right22Cache) 0 224 = true :=
  @audit_join _ 0 192 32 right22ForestOK0N192 right22ForestOK192

theorem right22ForestOK : ∀ i < right22Cache.portBook.size, (Forest.checkPort right22Forest right22Crossing right22Layout right22Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right22SideChecked i hi)
    (audit_at right22ForestOK0N224 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right23ForestOK0 : audit (Forest.cachedPort right23Sides right23Forest right23Crossing right23Layout right23Cache) 0 96 = true := by decide +kernel

private theorem right23ForestOK96 : audit (Forest.cachedPort right23Sides right23Forest right23Crossing right23Layout right23Cache) 96 96 = true := by decide +kernel

private theorem right23ForestOK192 : audit (Forest.cachedPort right23Sides right23Forest right23Crossing right23Layout right23Cache) 192 60 = true := by decide +kernel

private theorem right23ForestOK0N192 : audit (Forest.cachedPort right23Sides right23Forest right23Crossing right23Layout right23Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right23ForestOK0 right23ForestOK96

private theorem right23ForestOK0N252 : audit (Forest.cachedPort right23Sides right23Forest right23Crossing right23Layout right23Cache) 0 252 = true :=
  @audit_join _ 0 192 60 right23ForestOK0N192 right23ForestOK192

theorem right23ForestOK : ∀ i < right23Cache.portBook.size, (Forest.checkPort right23Forest right23Crossing right23Layout right23Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right23SideChecked i hi)
    (audit_at right23ForestOK0N252 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskForestChecks/Right24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem right24ForestOK0 : audit (Forest.cachedPort right24Sides right24Forest right24Crossing right24Layout right24Cache) 0 96 = true := by decide +kernel

private theorem right24ForestOK96 : audit (Forest.cachedPort right24Sides right24Forest right24Crossing right24Layout right24Cache) 96 96 = true := by decide +kernel

private theorem right24ForestOK192 : audit (Forest.cachedPort right24Sides right24Forest right24Crossing right24Layout right24Cache) 192 70 = true := by decide +kernel

private theorem right24ForestOK0N192 : audit (Forest.cachedPort right24Sides right24Forest right24Crossing right24Layout right24Cache) 0 192 = true :=
  @audit_join _ 0 96 96 right24ForestOK0 right24ForestOK96

private theorem right24ForestOK0N262 : audit (Forest.cachedPort right24Sides right24Forest right24Crossing right24Layout right24Cache) 0 262 = true :=
  @audit_join _ 0 192 70 right24ForestOK0N192 right24ForestOK192

theorem right24ForestOK : ∀ i < right24Cache.portBook.size, (Forest.checkPort right24Forest right24Crossing right24Layout right24Cache) i = true :=
  fun i hi => Forest.cachedPort_sound hi (right24SideChecked i hi)
    (audit_at right24ForestOK0N262 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
