-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right13ColorSlot0 : audit (ProductPhase.slot right13Products) 0 128 = true := by decide +kernel

private theorem right13ColorSlot128 : audit (ProductPhase.slot right13Products) 128 128 = true := by decide +kernel

private theorem right13ColorSlot256 : audit (ProductPhase.slot right13Products) 256 128 = true := by decide +kernel

private theorem right13ColorSlot384 : audit (ProductPhase.slot right13Products) 384 128 = true := by decide +kernel

private theorem right13ColorSlot0N256 : audit (ProductPhase.slot right13Products) 0 256 = true :=
  @audit_join _ 0 128 128 right13ColorSlot0 right13ColorSlot128

private theorem right13ColorSlot256N256 : audit (ProductPhase.slot right13Products) 256 256 = true :=
  @audit_join _ 256 128 128 right13ColorSlot256 right13ColorSlot384

private theorem right13ColorSlot0N512 : audit (ProductPhase.slot right13Products) 0 512 = true :=
  @audit_join _ 0 256 256 right13ColorSlot0N256 right13ColorSlot256N256

theorem right13ColorSlots : ∀ i < 2^right13Products.bits, Products.colorSlot right13Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right13ColorSlot0N512 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
