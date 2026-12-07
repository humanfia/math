-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left27.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left27ColorSlotPart0To3
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Left27.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left27ColorSlotChunkAt0Count4096 : audit left27ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left27ColorSlotPart0 Parts.left27ColorSlotPart1

private theorem left27ColorSlotChunkAt4096Count4096 : audit left27ShapeSlot 4096 4096 = true :=
  @audit_join _ 4096 2048 2048 Parts.left27ColorSlotPart2 Parts.left27ColorSlotPart3

private theorem left27ColorSlot0N8192 : audit left27ShapeSlot 0 8192 = true :=
  @audit_join _ 0 4096 4096 left27ColorSlotChunkAt0Count4096 left27ColorSlotChunkAt4096Count4096

theorem left27ColorSlots : ∀ i < 2^left27Products.bits, Products.colorSlot left27Products i = true :=
  fun i hi => ProductPhase.slot_sound (left27ShapeSlot_sound ShapeTables.pairsChecked (audit_at left27ColorSlot0N8192 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
