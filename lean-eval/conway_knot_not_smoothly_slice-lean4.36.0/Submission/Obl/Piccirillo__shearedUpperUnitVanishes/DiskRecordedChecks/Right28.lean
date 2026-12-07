-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Right28ReadsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right28Reads0N8192 : audit (Products.readsSlot right28Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.right28ReadsPart0 Parts.right28ReadsPart1

theorem right28RecordedSlots : ∀ i < 2^right28Products.bits, Products.slotCheck right28Products (Products.recorded right28Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right28Reads0N8192 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
