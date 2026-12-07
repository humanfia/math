-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left14ColorSlot0 : audit (ProductPhase.slot left14Products) 0 128 = true := by decide +kernel

private theorem left14ColorSlot128 : audit (ProductPhase.slot left14Products) 128 128 = true := by decide +kernel

private theorem left14ColorSlot0N256 : audit (ProductPhase.slot left14Products) 0 256 = true :=
  @audit_join _ 0 128 128 left14ColorSlot0 left14ColorSlot128

theorem left14ColorSlots : ∀ i < 2^left14Products.bits, Products.colorSlot left14Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at left14ColorSlot0N256 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
