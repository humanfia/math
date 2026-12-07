-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Left22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left22

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Left22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left22Reads0 : audit (Products.readsSlot left22Products) 0 512 = true := by decide +kernel

private theorem left22Reads512 : audit (Products.readsSlot left22Products) 512 512 = true := by decide +kernel

private theorem left22Reads1024 : audit (Products.readsSlot left22Products) 1024 512 = true := by decide +kernel

private theorem left22Reads1536 : audit (Products.readsSlot left22Products) 1536 512 = true := by decide +kernel

private theorem left22Reads2048 : audit (Products.readsSlot left22Products) 2048 512 = true := by decide +kernel

private theorem left22Reads2560 : audit (Products.readsSlot left22Products) 2560 512 = true := by decide +kernel

private theorem left22Reads3072 : audit (Products.readsSlot left22Products) 3072 512 = true := by decide +kernel

private theorem left22Reads3584 : audit (Products.readsSlot left22Products) 3584 512 = true := by decide +kernel

private theorem left22Reads0N1024 : audit (Products.readsSlot left22Products) 0 1024 = true :=
  @audit_join _ 0 512 512 left22Reads0 left22Reads512

private theorem left22Reads1024N1024 : audit (Products.readsSlot left22Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 left22Reads1024 left22Reads1536

private theorem left22Reads2048N1024 : audit (Products.readsSlot left22Products) 2048 1024 = true :=
  @audit_join _ 2048 512 512 left22Reads2048 left22Reads2560

private theorem left22Reads3072N1024 : audit (Products.readsSlot left22Products) 3072 1024 = true :=
  @audit_join _ 3072 512 512 left22Reads3072 left22Reads3584

private theorem left22Reads0N2048 : audit (Products.readsSlot left22Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 left22Reads0N1024 left22Reads1024N1024

private theorem left22Reads2048N2048 : audit (Products.readsSlot left22Products) 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left22Reads2048N1024 left22Reads3072N1024

private theorem left22Reads0N4096 : audit (Products.readsSlot left22Products) 0 4096 = true :=
  @audit_join _ 0 2048 2048 left22Reads0N2048 left22Reads2048N2048

theorem left22RecordedSlots : ∀ i < 2^left22Products.bits, Products.slotCheck left22Products (Products.recorded left22Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at left22Reads0N4096 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
