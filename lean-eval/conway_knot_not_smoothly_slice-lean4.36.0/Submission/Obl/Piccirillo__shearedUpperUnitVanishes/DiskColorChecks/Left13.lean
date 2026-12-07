-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left13.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left13
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left13.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left13ColorSlot0 : audit (ProductPhase.slot left13Products) 0 128 = true := by decide +kernel

private theorem left13ColorSlot128 : audit (ProductPhase.slot left13Products) 128 128 = true := by decide +kernel

private theorem left13ColorSlot0N256 : audit (ProductPhase.slot left13Products) 0 256 = true :=
  @audit_join _ 0 128 128 left13ColorSlot0 left13ColorSlot128

theorem left13ColorSlots : ∀ i < 2^left13Products.bits, Products.colorSlot left13Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at left13ColorSlot0N256 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
