-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right19

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right19Reads0 : audit (Products.readsSlot right19Products) 0 512 = true := by decide +kernel

theorem right19RecordedSlots : ∀ i < 2^right19Products.bits, Products.slotCheck right19Products (Products.recorded right19Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right19Reads0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
