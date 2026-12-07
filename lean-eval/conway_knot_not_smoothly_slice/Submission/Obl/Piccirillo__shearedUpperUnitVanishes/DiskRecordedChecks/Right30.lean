-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Right30ReadsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right30

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right30Reads0N8192 : audit (Products.readsSlot right30Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.right30ReadsPart0 Parts.right30ReadsPart1

theorem right30RecordedSlots : ∀ i < 2^right30Products.bits, Products.slotCheck right30Products (Products.recorded right30Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right30Reads0N8192 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
