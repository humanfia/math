-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left26.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left26ColorSlotPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Left26.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left26ColorSlotChunkAt0Count4096 : audit left26ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left26ColorSlotPart0 Parts.left26ColorSlotPart1

private theorem left26ColorSlotChunkAt4096Count4096 : audit left26ShapeSlot 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 Parts.left26ColorSlotPart2 Parts.left26ColorSlotPart3

private theorem left26ColorSlot0N8192 : audit left26ShapeSlot 0 8192 = true :=
  @audit_join _ 0 4096 4096 left26ColorSlotChunkAt0Count4096 left26ColorSlotChunkAt4096Count4096

theorem left26ColorSlots : ∀ i < 2^left26Products.bits, Products.colorSlot left26Products i = true :=
  fun i hi => ProductPhase.slot_sound (left26ShapeSlot_sound ShapeTables.pairsChecked (audit_at left26ColorSlot0N8192 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
