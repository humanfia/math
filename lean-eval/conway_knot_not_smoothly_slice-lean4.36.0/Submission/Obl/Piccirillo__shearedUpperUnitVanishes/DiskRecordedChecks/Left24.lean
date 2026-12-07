-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left24.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left24.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left24Reads0 : audit (Products.readsSlot left24Products) 0 512 = true := by decide +kernel

private theorem left24Reads512 : audit (Products.readsSlot left24Products) 512 512 = true := by decide +kernel

private theorem left24Reads1024 : audit (Products.readsSlot left24Products) 1024 512 = true := by decide +kernel

private theorem left24Reads1536 : audit (Products.readsSlot left24Products) 1536 512 = true := by decide +kernel

private theorem left24Reads2048 : audit (Products.readsSlot left24Products) 2048 512 = true := by decide +kernel

private theorem left24Reads2560 : audit (Products.readsSlot left24Products) 2560 512 = true := by decide +kernel

private theorem left24Reads3072 : audit (Products.readsSlot left24Products) 3072 512 = true := by decide +kernel

private theorem left24Reads3584 : audit (Products.readsSlot left24Products) 3584 512 = true := by decide +kernel

private theorem left24Reads0N1024 : audit (Products.readsSlot left24Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left24Reads0 left24Reads512

private theorem left24Reads1024N1024 : audit (Products.readsSlot left24Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left24Reads1024 left24Reads1536

private theorem left24Reads2048N1024 : audit (Products.readsSlot left24Products) 2048 1024 = true :=
  @audit_join _ 2048 512 512 left24Reads2048 left24Reads2560

private theorem left24Reads3072N1024 : audit (Products.readsSlot left24Products) 3072 1024 = true :=
  @audit_join _ 3072 512 512 left24Reads3072 left24Reads3584

private theorem left24Reads0N2048 : audit (Products.readsSlot left24Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left24Reads0N1024 left24Reads1024N1024

private theorem left24Reads2048N2048 : audit (Products.readsSlot left24Products) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left24Reads2048N1024 left24Reads3072N1024

private theorem left24Reads0N4096 : audit (Products.readsSlot left24Products) 0 4096 = true :=
  @audit_join _ 0 2048 2048 left24Reads0N2048 left24Reads2048N2048

theorem left24RecordedSlots : ∀ i < 2^left24Products.bits, Products.slotCheck left24Products (Products.recorded left24Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left24Reads0N4096 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
