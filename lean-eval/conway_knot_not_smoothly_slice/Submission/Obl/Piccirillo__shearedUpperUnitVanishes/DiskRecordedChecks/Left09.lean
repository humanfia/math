-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left09.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left09

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left09.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left09Reads0 : audit (Products.readsSlot left09Products) 0 128 = true := by decide +kernel

theorem left09RecordedSlots : ∀ i < 2^left09Products.bits, Products.slotCheck left09Products (Products.recorded left09Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left09Reads0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
