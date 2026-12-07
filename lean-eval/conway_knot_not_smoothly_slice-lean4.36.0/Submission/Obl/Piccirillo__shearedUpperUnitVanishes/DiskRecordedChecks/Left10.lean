-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left10

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left10Reads0 : audit (Products.readsSlot left10Products) 0 128 = true := by decide +kernel

theorem left10RecordedSlots : ∀ i < 2^left10Products.bits, Products.slotCheck left10Products (Products.recorded left10Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left10Reads0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
