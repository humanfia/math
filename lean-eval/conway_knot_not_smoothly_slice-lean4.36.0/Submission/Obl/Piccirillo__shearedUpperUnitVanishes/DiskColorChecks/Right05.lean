-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right05.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right05
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right05.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right05ColorSlot0 : audit (ProductPhase.slot right05Products) 0 16 = true := by decide +kernel

theorem right05ColorSlots : ∀ i < 2^right05Products.bits, Products.colorSlot right05Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right05ColorSlot0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
