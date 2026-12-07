-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right15ColorSlot0 : audit (ProductPhase.slot right15Products) 0 128 = true := by decide +kernel

private theorem right15ColorSlot128 : audit (ProductPhase.slot right15Products) 128 128 = true := by decide +kernel

private theorem right15ColorSlot0N256 : audit (ProductPhase.slot right15Products) 0 256 = true :=
  @audit_join _ 0 128 128 right15ColorSlot0 right15ColorSlot128

theorem right15ColorSlots : ∀ i < 2^right15Products.bits, Products.colorSlot right15Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right15ColorSlot0N256 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
