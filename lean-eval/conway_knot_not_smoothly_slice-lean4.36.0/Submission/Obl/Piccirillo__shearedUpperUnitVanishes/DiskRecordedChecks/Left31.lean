-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.RecordedChecks.Left31ReadsPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left31

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left31ReadsChunkAt0Count8192 : audit (Products.readsSlot left31Products) 0 8192 = true :=
  @audit_join _ 0 4096 4096 Parts.left31ReadsPart0 Parts.left31ReadsPart1

private theorem left31ReadsChunkAt8192Count8192 : audit (Products.readsSlot left31Products) 8192 8192 = true :=
  @audit_join _ 8192 4096 4096 Parts.left31ReadsPart2 Parts.left31ReadsPart3

private theorem left31Reads0N16384 : audit (Products.readsSlot left31Products) 0 16384 = true :=
  @audit_join _ 0 8192 8192 left31ReadsChunkAt0Count8192 left31ReadsChunkAt8192Count8192

theorem left31RecordedSlots : ∀ i < 2^left31Products.bits, Products.slotCheck left31Products (Products.recorded left31Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left31Reads0N16384 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
