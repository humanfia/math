-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left31.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left31ColorSlotPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left31ColorSlotPart4To7
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Left31.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left31ColorSlotChunkAt0Count4096 : audit left31ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left31ColorSlotPart0 Parts.left31ColorSlotPart1

private theorem left31ColorSlotChunkAt4096Count4096 : audit left31ShapeSlot 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 Parts.left31ColorSlotPart2 Parts.left31ColorSlotPart3

private theorem left31ColorSlotChunkAt8192Count4096 : audit left31ShapeSlot 8192 4096 = true :=
  @audit_join _ 8192 2048 2048 Parts.left31ColorSlotPart4 Parts.left31ColorSlotPart5

private theorem left31ColorSlotChunkAt12288Count4096 : audit left31ShapeSlot 12288 4096 = true :=
  @audit_join _ 12288 2048 2048 Parts.left31ColorSlotPart6 Parts.left31ColorSlotPart7

private theorem left31ColorSlotChunkAt0Count8192 : audit left31ShapeSlot 0 8192 = true :=
  @audit_join _ 0 4096 4096 left31ColorSlotChunkAt0Count4096 left31ColorSlotChunkAt4096Count4096

private theorem left31ColorSlotChunkAt8192Count8192 : audit left31ShapeSlot 8192 8192 = true :=
  @audit_join _ 8192 4096 4096 left31ColorSlotChunkAt8192Count4096 left31ColorSlotChunkAt12288Count4096

private theorem left31ColorSlot0N16384 : audit left31ShapeSlot 0 16384 = true :=
  @audit_join _ 0 8192 8192 left31ColorSlotChunkAt0Count8192 left31ColorSlotChunkAt8192Count8192

theorem left31ColorSlots : ∀ i < 2^left31Products.bits, Products.colorSlot left31Products i = true :=
  fun i hi => ProductPhase.slot_sound (left31ShapeSlot_sound ShapeTables.pairsChecked (audit_at left31ColorSlot0N16384 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
