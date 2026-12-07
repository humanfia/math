-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right22

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right22Reads0 : audit (Products.readsSlot right22Products) 0 512 = true := by decide +kernel

private theorem right22Reads512 : audit (Products.readsSlot right22Products) 512 512 = true := by decide +kernel

private theorem right22Reads1024 : audit (Products.readsSlot right22Products) 1024 512 = true := by decide +kernel

private theorem right22Reads1536 : audit (Products.readsSlot right22Products) 1536 512 = true := by decide +kernel

private theorem right22Reads0N1024 : audit (Products.readsSlot right22Products) 0 1024 = true :=
  @audit_join _ 0 512 512 right22Reads0 right22Reads512

private theorem right22Reads1024N1024 : audit (Products.readsSlot right22Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 right22Reads1024 right22Reads1536

private theorem right22Reads0N2048 : audit (Products.readsSlot right22Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right22Reads0N1024 right22Reads1024N1024

theorem right22RecordedSlots : ∀ i < 2^right22Products.bits, Products.slotCheck right22Products (Products.recorded right22Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right22Reads0N2048 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
