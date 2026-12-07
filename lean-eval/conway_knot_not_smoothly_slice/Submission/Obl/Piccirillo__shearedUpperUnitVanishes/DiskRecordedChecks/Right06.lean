-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right06

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right06.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right06Reads0 : audit (Products.readsSlot right06Products) 0 32 = true := by decide +kernel

theorem right06RecordedSlots : ∀ i < 2^right06Products.bits, Products.slotCheck right06Products (Products.recorded right06Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right06Reads0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
