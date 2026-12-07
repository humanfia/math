-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right16ColorSlot0 : audit (ProductPhase.slot right16Products) 0 128 = true := by decide +kernel

private theorem right16ColorSlot128 : audit (ProductPhase.slot right16Products) 128 128 = true := by decide +kernel

private theorem right16ColorSlot256 : audit (ProductPhase.slot right16Products) 256 128 = true := by decide +kernel

private theorem right16ColorSlot384 : audit (ProductPhase.slot right16Products) 384 128 = true := by decide +kernel

private theorem right16ColorSlot0N256 : audit (ProductPhase.slot right16Products) 0 256 = true :=
  @audit_join _ 0 128 128 right16ColorSlot0 right16ColorSlot128

private theorem right16ColorSlot256N256 : audit (ProductPhase.slot right16Products) 256 256 = true :=
  @audit_join _ 256 128 128 right16ColorSlot256 right16ColorSlot384

private theorem right16ColorSlot0N512 : audit (ProductPhase.slot right16Products) 0 512 = true :=
  @audit_join _ 0 256 256 right16ColorSlot0N256 right16ColorSlot256N256

theorem right16ColorSlots : ∀ i < 2^right16Products.bits, Products.colorSlot right16Products i = true :=
  fun i hi => ProductPhase.slot_sound (audit_at right16ColorSlot0N512 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
