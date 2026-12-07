-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left07.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left07
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left07.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left07ColorSlot0 : audit (ProductPhase.slot left07Products) 0 32 = true := by decide +kernel

theorem left07ColorSlots : ∀ i < 2^left07Products.bits, Products.colorSlot left07Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at left07ColorSlot0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
