-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left23ColorSlotPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Left23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left23ColorSlot0N4096 : audit left23ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left23ColorSlotPart0 Parts.left23ColorSlotPart1

theorem left23ColorSlots : ∀ i < 2^left23Products.bits, Products.colorSlot left23Products i = true :=
  fun i hi => ProductPhase.slot_sound (left23ShapeSlot_sound ShapeTables.pairsChecked (audit_at left23ColorSlot0N4096 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
