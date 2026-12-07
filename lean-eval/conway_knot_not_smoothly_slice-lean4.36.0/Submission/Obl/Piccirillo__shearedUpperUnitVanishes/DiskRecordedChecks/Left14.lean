-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left14.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left14

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left14.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left14Reads0 : audit (Products.readsSlot left14Products) 0 256 = true := by decide +kernel

theorem left14RecordedSlots : ∀ i < 2^left14Products.bits, Products.slotCheck left14Products (Products.recorded left14Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left14Reads0 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
