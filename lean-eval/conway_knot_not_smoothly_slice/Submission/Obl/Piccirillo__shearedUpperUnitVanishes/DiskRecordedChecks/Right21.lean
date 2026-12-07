-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskRecordedChecks/Right21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskRecordedProducts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right21

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskRecordedChecks/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right21Reads0 : audit (Products.readsSlot right21Products) 0 512 = true := by decide +kernel

private theorem right21Reads512 : audit (Products.readsSlot right21Products) 512 512 = true := by decide +kernel

private theorem right21Reads1024 : audit (Products.readsSlot right21Products) 1024 512 = true := by decide +kernel

private theorem right21Reads1536 : audit (Products.readsSlot right21Products) 1536 512 = true := by decide +kernel

private theorem right21Reads0N1024 : audit (Products.readsSlot right21Products) 0 1024 = true :=
  @audit_join _ 0 512 512 right21Reads0 right21Reads512

private theorem right21Reads1024N1024 : audit (Products.readsSlot right21Products) 1024 1024 = true :=
  @audit_join _ 1024 512 512 right21Reads1024 right21Reads1536

private theorem right21Reads0N2048 : audit (Products.readsSlot right21Products) 0 2048 = true :=
  @audit_join _ 0 1024 1024 right21Reads0N1024 right21Reads1024N1024

theorem right21RecordedSlots : ∀ i < 2^right21Products.bits, Products.slotCheck right21Products (Products.recorded right21Products) i = true :=
  fun i hi => Products.slot_recorded _ i (audit_at right21Reads0N2048 (Nat.zero_le i) hi)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
