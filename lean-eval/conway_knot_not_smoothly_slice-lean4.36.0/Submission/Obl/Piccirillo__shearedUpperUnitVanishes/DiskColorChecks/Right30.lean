-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Right30ColorSlotPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Right30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right30ColorSlotChunkAt0Count4096 : audit right30ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.right30ColorSlotPart0 Parts.right30ColorSlotPart1

private theorem right30ColorSlotChunkAt4096Count4096 : audit right30ShapeSlot 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 Parts.right30ColorSlotPart2 Parts.right30ColorSlotPart3

private theorem right30ColorSlot0N8192 : audit right30ShapeSlot 0 8192 = true :=
  @audit_join _ 0 4096 4096 right30ColorSlotChunkAt0Count4096 right30ColorSlotChunkAt4096Count4096

theorem right30ColorSlots : ∀ i < 2^right30Products.bits, Products.colorSlot right30Products i = true :=
  fun i hi => ProductPhase.slot_sound (right30ShapeSlot_sound ShapeTables.pairsChecked (audit_at right30ColorSlot0N8192 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
