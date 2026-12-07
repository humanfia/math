-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right17ColorSlot0 : audit (ProductPhase.slot right17Products) 0 128 = true := by decide +kernel

private theorem right17ColorSlot128 : audit (ProductPhase.slot right17Products) 128 128 = true := by decide +kernel

private theorem right17ColorSlot256 : audit (ProductPhase.slot right17Products) 256 128 = true := by decide +kernel

private theorem right17ColorSlot384 : audit (ProductPhase.slot right17Products) 384 128 = true := by decide +kernel

private theorem right17ColorSlot0N256 : audit (ProductPhase.slot right17Products) 0 256 = true :=
  @audit_join _ 0 128 128 right17ColorSlot0 right17ColorSlot128

private theorem right17ColorSlot256N256 : audit (ProductPhase.slot right17Products) 256 256 = true :=
  @audit_join _ 256 128 128 right17ColorSlot256 right17ColorSlot384

private theorem right17ColorSlot0N512 : audit (ProductPhase.slot right17Products) 0 512 = true :=
  @audit_join _ 0 256 256 right17ColorSlot0N256 right17ColorSlot256N256

theorem right17ColorSlots : ∀ i < 2^right17Products.bits, Products.colorSlot right17Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right17ColorSlot0N512 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
