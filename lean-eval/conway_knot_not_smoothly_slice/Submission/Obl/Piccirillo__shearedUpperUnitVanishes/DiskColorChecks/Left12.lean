-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left12
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left12.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left12ColorSlot0 : audit (ProductPhase.slot left12Products) 0 1 = true := by decide +kernel

theorem left12ColorSlots : ∀ i < 2^left12Products.bits, Products.colorSlot left12Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at left12ColorSlot0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
