-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left19.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left19

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left19.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left19Reads0 : audit (Products.readsSlot left19Products) 0 512 = true := by decide +kernel

private theorem left19Reads512 : audit (Products.readsSlot left19Products) 512 512 = true := by decide +kernel

private theorem left19Reads1024 : audit (Products.readsSlot left19Products) 1024 512 = true := by decide +kernel

private theorem left19Reads1536 : audit (Products.readsSlot left19Products) 1536 512 = true := by decide +kernel

private theorem left19Reads0N1024 : audit (Products.readsSlot left19Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left19Reads0 left19Reads512

private theorem left19Reads1024N1024 : audit (Products.readsSlot left19Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left19Reads1024 left19Reads1536

private theorem left19Reads0N2048 : audit (Products.readsSlot left19Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left19Reads0N1024 left19Reads1024N1024

theorem left19RecordedSlots : ∀ i < 2^left19Products.bits, Products.slotCheck left19Products (Products.recorded left19Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left19Reads0N2048 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
