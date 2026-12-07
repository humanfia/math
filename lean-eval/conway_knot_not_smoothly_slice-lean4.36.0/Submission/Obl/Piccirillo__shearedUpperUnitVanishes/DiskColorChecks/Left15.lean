-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left15ColorSlot0 : audit (ProductPhase.slot left15Products) 0 128 = true := by decide +kernel

private theorem left15ColorSlot128 : audit (ProductPhase.slot left15Products) 128 128 = true := by decide +kernel

private theorem left15ColorSlot256 : audit (ProductPhase.slot left15Products) 256 128 = true := by decide +kernel

private theorem left15ColorSlot384 : audit (ProductPhase.slot left15Products) 384 128 = true := by decide +kernel

private theorem left15ColorSlot512 : audit (ProductPhase.slot left15Products) 512 128 = true := by decide +kernel

private theorem left15ColorSlot640 : audit (ProductPhase.slot left15Products) 640 128 = true := by decide +kernel

private theorem left15ColorSlot768 : audit (ProductPhase.slot left15Products) 768 128 = true := by decide +kernel

private theorem left15ColorSlot896 : audit (ProductPhase.slot left15Products) 896 128 = true := by decide +kernel

private theorem left15ColorSlot0N256 : audit (ProductPhase.slot left15Products) 0 256 = true :=
  @audit_join _ 0 128 128 left15ColorSlot0 left15ColorSlot128

private theorem left15ColorSlot256N256 : audit (ProductPhase.slot left15Products) 256 256 = true :=
  @audit_join _ 256 128 128 left15ColorSlot256 left15ColorSlot384

private theorem left15ColorSlot512N256 : audit (ProductPhase.slot left15Products) 512 256 = true :=
  @audit_join _ 512 128 128 left15ColorSlot512 left15ColorSlot640

private theorem left15ColorSlot768N256 : audit (ProductPhase.slot left15Products) 768 256 = true :=
  @audit_join _ 768 128 128 left15ColorSlot768 left15ColorSlot896

private theorem left15ColorSlot0N512 : audit (ProductPhase.slot left15Products) 0 512 = true :=
  @audit_join _ 0 256 256 left15ColorSlot0N256 left15ColorSlot256N256

private theorem left15ColorSlot512N512 : audit (ProductPhase.slot left15Products) 512 512 = true :=
  @audit_join _ 512 256 256 left15ColorSlot512N256 left15ColorSlot768N256

private theorem left15ColorSlot0N1024 : audit (ProductPhase.slot left15Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left15ColorSlot0N512 left15ColorSlot512N512

theorem left15ColorSlots : ∀ i < 2^left15Products.bits, Products.colorSlot left15Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at left15ColorSlot0N1024 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
