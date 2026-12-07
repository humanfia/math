-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right29.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Right29ReadsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right29

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right29.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right29Reads0N8192 : audit (Products.readsSlot right29Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.right29ReadsPart0 Parts.right29ReadsPart1

theorem right29RecordedSlots : ∀ i < 2^right29Products.bits, Products.slotCheck right29Products (Products.recorded right29Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right29Reads0N8192 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
