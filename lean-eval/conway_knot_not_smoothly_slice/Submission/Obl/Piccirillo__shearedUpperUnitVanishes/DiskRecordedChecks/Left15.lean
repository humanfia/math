-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left15.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left15

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left15.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left15Reads0 : audit (Products.readsSlot left15Products) 0 512 = true := by decide +kernel

private theorem left15Reads512 : audit (Products.readsSlot left15Products) 512 512 = true := by decide +kernel

private theorem left15Reads0N1024 : audit (Products.readsSlot left15Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left15Reads0 left15Reads512

theorem left15RecordedSlots : ∀ i < 2^left15Products.bits, Products.slotCheck left15Products (Products.recorded left15Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left15Reads0N1024 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
