-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Right27ColorSlotPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Right27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right27ColorSlotChunkAt0Count4096 : audit right27ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.right27ColorSlotPart0 Parts.right27ColorSlotPart1

private theorem right27ColorSlotChunkAt4096Count4096 : audit right27ShapeSlot 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 Parts.right27ColorSlotPart2 Parts.right27ColorSlotPart3

private theorem right27ColorSlot0N8192 : audit right27ShapeSlot 0 8192 = true :=
  @audit_join _ 0 4096 4096 right27ColorSlotChunkAt0Count4096 right27ColorSlotChunkAt4096Count4096

theorem right27ColorSlots : ∀ i < 2^right27Products.bits, Products.colorSlot right27Products i = true :=
  fun i hi => ProductPhase.slot_sound (right27ShapeSlot_sound ShapeTables.pairsChecked (audit_at right27ColorSlot0N8192 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
