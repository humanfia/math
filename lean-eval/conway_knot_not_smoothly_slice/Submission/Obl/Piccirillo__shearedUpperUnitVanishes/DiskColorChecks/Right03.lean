-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right03.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right03
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right03.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right03ColorSlot0 : audit (ProductPhase.slot right03Products) 0 2 = true := by decide +kernel

theorem right03ColorSlots : ∀ i < 2^right03Products.bits, Products.colorSlot right03Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right03ColorSlot0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
