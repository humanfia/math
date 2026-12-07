-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left16ColorSlot0 : audit (ProductPhase.slot left16Products) 0 128 = true := by decide +kernel

private theorem left16ColorSlot128 : audit (ProductPhase.slot left16Products) 128 128 = true := by decide +kernel

private theorem left16ColorSlot256 : audit (ProductPhase.slot left16Products) 256 128 = true := by decide +kernel

private theorem left16ColorSlot384 : audit (ProductPhase.slot left16Products) 384 128 = true := by decide +kernel

private theorem left16ColorSlot0N256 : audit (ProductPhase.slot left16Products) 0 256 = true :=
  @audit_join _ 0 128 128 left16ColorSlot0 left16ColorSlot128

private theorem left16ColorSlot256N256 : audit (ProductPhase.slot left16Products) 256 256 = true :=
  @audit_join _ 256 128 128 left16ColorSlot256 left16ColorSlot384

private theorem left16ColorSlot0N512 : audit (ProductPhase.slot left16Products) 0 512 = true :=
  @audit_join _ 0 256 256 left16ColorSlot0N256 left16ColorSlot256N256

theorem left16ColorSlots : ∀ i < 2^left16Products.bits, Products.colorSlot left16Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at left16ColorSlot0N512 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
