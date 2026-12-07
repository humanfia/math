-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskAuditParts.ColorChecks.Left20ColorSlotPart0To1
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskColorChecks/Left20.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left20ColorSlot0N4096 : audit left20ShapeSlot 0 4096 = true :=
  @audit_join _ 0 2048 2048 Parts.left20ColorSlotPart0 Parts.left20ColorSlotPart1

theorem left20ColorSlots : ∀ i < 2^left20Products.bits, Products.colorSlot left20Products i = true :=
  fun i hi => ProductPhase.slot_sound (left20ShapeSlot_sound ShapeTables.pairsChecked (audit_at left20ColorSlot0N4096 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
