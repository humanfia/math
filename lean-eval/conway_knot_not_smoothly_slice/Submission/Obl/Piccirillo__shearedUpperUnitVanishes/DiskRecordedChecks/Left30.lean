-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Left30ReadsPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left30

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left30ReadsChunkAt0Count8192 : audit (Products.readsSlot left30Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.left30ReadsPart0 Parts.left30ReadsPart1

private theorem left30ReadsChunkAt8192Count8192 : audit (Products.readsSlot left30Products) 8192 8192 = true :=
  @audit_join _ 8192 4096 4096 Parts.left30ReadsPart2 Parts.left30ReadsPart3

private theorem left30Reads0N16384 : audit (Products.readsSlot left30Products) 0 16384 = true :=
  @audit_join _ 0 8192 8192 left30ReadsChunkAt0Count8192 left30ReadsChunkAt8192Count8192

theorem left30RecordedSlots : ∀ i < 2^left30Products.bits, Products.slotCheck left30Products (Products.recorded left30Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left30Reads0N16384 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
