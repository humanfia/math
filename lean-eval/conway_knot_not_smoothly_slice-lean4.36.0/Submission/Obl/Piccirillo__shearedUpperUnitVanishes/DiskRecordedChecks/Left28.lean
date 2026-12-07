-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left28.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Left28ReadsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left28

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left28.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left28Reads0N8192 : audit (Products.readsSlot left28Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.left28ReadsPart0 Parts.left28ReadsPart1

theorem left28RecordedSlots : ∀ i < 2^left28Products.bits, Products.slotCheck left28Products (Products.recorded left28Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left28Reads0N8192 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
