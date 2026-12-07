-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Left26ReadsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left26

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left26Reads0N8192 : audit (Products.readsSlot left26Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.left26ReadsPart0 Parts.left26ReadsPart1

theorem left26RecordedSlots : ∀ i < 2^left26Products.bits, Products.slotCheck left26Products (Products.recorded left26Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left26Reads0N8192 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
