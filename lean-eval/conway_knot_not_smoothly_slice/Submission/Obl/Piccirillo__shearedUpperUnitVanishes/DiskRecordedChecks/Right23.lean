-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right23

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right23Reads0 : audit (Products.readsSlot right23Products) 0 512 = true := by decide +kernel

private theorem right23Reads512 : audit (Products.readsSlot right23Products) 512 512 = true := by decide +kernel

private theorem right23Reads1024 : audit (Products.readsSlot right23Products) 1024 512 = true := by decide +kernel

private theorem right23Reads1536 : audit (Products.readsSlot right23Products) 1536 512 = true := by decide +kernel

private theorem right23Reads0N1024 : audit (Products.readsSlot right23Products) 0 1024 = true :=
  @audit_join _ 0 512 512 right23Reads0 right23Reads512

private theorem right23Reads1024N1024 : audit (Products.readsSlot right23Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 right23Reads1024 right23Reads1536

private theorem right23Reads0N2048 : audit (Products.readsSlot right23Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right23Reads0N1024 right23Reads1024N1024

theorem right23RecordedSlots : ∀ i < 2^right23Products.bits, Products.slotCheck right23Products (Products.recorded right23Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right23Reads0N2048 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
