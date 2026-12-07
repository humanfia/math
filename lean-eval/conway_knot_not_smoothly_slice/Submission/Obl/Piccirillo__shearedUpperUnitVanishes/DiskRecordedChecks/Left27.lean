-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Left27ReadsPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left27

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left27Reads0N8192 : audit (Products.readsSlot left27Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.left27ReadsPart0 Parts.left27ReadsPart1

theorem left27RecordedSlots : ∀ i < 2^left27Products.bits, Products.slotCheck left27Products (Products.recorded left27Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left27Reads0N8192 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
