-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right25.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Right25ColorSlotPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Right25.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right25ColorSlot0N4096 : audit right25ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.right25ColorSlotPart0 Parts.right25ColorSlotPart1

theorem right25ColorSlots : ∀ i < 2^right25Products.bits, Products.colorSlot right25Products i = true :=
  fun i hi => ProductPhase.slot_sound (right25ShapeSlot_sound ShapeTables.pairsChecked (audit_at right25ColorSlot0N4096 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
