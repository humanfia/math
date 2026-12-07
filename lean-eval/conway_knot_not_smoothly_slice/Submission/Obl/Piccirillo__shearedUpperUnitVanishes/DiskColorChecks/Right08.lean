-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right08.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right08ColorSlot0 : audit (ProductPhase.slot right08Products) 0 32 = true := by decide +kernel

theorem right08ColorSlots : ∀ i < 2^right08Products.bits, Products.colorSlot right08Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right08ColorSlot0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
