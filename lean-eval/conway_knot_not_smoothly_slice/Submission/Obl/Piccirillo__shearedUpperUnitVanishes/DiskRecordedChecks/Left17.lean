-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left17.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left17

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left17.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left17Reads0 : audit (Products.readsSlot left17Products) 0 512 = true := by decide +kernel

private theorem left17Reads512 : audit (Products.readsSlot left17Products) 512 512 = true := by decide +kernel

private theorem left17Reads1024 : audit (Products.readsSlot left17Products) 1024 512 = true := by decide +kernel

private theorem left17Reads1536 : audit (Products.readsSlot left17Products) 1536 512 = true := by decide +kernel

private theorem left17Reads0N1024 : audit (Products.readsSlot left17Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left17Reads0 left17Reads512

private theorem left17Reads1024N1024 : audit (Products.readsSlot left17Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left17Reads1024 left17Reads1536

private theorem left17Reads0N2048 : audit (Products.readsSlot left17Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left17Reads0N1024 left17Reads1024N1024

theorem left17RecordedSlots : ∀ i < 2^left17Products.bits, Products.slotCheck left17Products (Products.recorded left17Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left17Reads0N2048 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
