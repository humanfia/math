-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left16

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left16.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left16Reads0 : audit (Products.readsSlot left16Products) 0 512 = true := by decide +kernel

theorem left16RecordedSlots : ∀ i < 2^left16Products.bits, Products.slotCheck left16Products (Products.recorded left16Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left16Reads0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
