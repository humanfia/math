-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left30.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left30ColorSlotPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left30ColorSlotPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Left30.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left30ColorSlotChunkAt0Count4096 : audit left30ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left30ColorSlotPart0 Parts.left30ColorSlotPart1

private theorem left30ColorSlotChunkAt4096Count4096 : audit left30ShapeSlot 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 Parts.left30ColorSlotPart2 Parts.left30ColorSlotPart3

private theorem left30ColorSlotChunkAt8192Count4096 : audit left30ShapeSlot 8192 4096 = true :=
  @audit_join _ 8192 2048 2048 Parts.left30ColorSlotPart4 Parts.left30ColorSlotPart5

private theorem left30ColorSlotChunkAt12288Count4096 : audit left30ShapeSlot 12288 4096 = true :=
  @audit_join _ 12288 2048 2048 Parts.left30ColorSlotPart6 Parts.left30ColorSlotPart7

private theorem left30ColorSlotChunkAt0Count8192 : audit left30ShapeSlot 0 8192 = true :=
  @audit_join _ 0 4096 4096 left30ColorSlotChunkAt0Count4096 left30ColorSlotChunkAt4096Count4096

private theorem left30ColorSlotChunkAt8192Count8192 : audit left30ShapeSlot 8192 8192 = true :=
  @audit_join _ 8192 4096 4096 left30ColorSlotChunkAt8192Count4096 left30ColorSlotChunkAt12288Count4096

private theorem left30ColorSlot0N16384 : audit left30ShapeSlot 0 16384 = true :=
  @audit_join _ 0 8192 8192 left30ColorSlotChunkAt0Count8192 left30ColorSlotChunkAt8192Count8192

theorem left30ColorSlots : ∀ i < 2^left30Products.bits, Products.colorSlot left30Products i = true :=
  fun i hi => ProductPhase.slot_sound (left30ShapeSlot_sound ShapeTables.pairsChecked (audit_at left30ColorSlot0N16384 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
