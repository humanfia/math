-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right21.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right21.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right21ColorSlot0 : audit right21ShapeSlot 0 128 = true := by decide +kernel

private theorem right21ColorSlot128 : audit right21ShapeSlot 128 128 = true := by decide +kernel

private theorem right21ColorSlot256 : audit right21ShapeSlot 256 128 = true := by decide +kernel

private theorem right21ColorSlot384 : audit right21ShapeSlot 384 128 = true := by decide +kernel

private theorem right21ColorSlot512 : audit right21ShapeSlot 512 128 = true := by decide +kernel

private theorem right21ColorSlot640 : audit right21ShapeSlot 640 128 = true := by decide +kernel

private theorem right21ColorSlot768 : audit right21ShapeSlot 768 128 = true := by decide +kernel

private theorem right21ColorSlot896 : audit right21ShapeSlot 896 128 = true := by decide +kernel

private theorem right21ColorSlot1024 : audit right21ShapeSlot 1024 128 = true := by decide +kernel

private theorem right21ColorSlot1152 : audit right21ShapeSlot 1152 128 = true := by decide +kernel

private theorem right21ColorSlot1280 : audit right21ShapeSlot 1280 128 = true := by decide +kernel

private theorem right21ColorSlot1408 : audit right21ShapeSlot 1408 128 = true := by decide +kernel

private theorem right21ColorSlot1536 : audit right21ShapeSlot 1536 128 = true := by decide +kernel

private theorem right21ColorSlot1664 : audit right21ShapeSlot 1664 128 = true := by decide +kernel

private theorem right21ColorSlot1792 : audit right21ShapeSlot 1792 128 = true := by decide +kernel

private theorem right21ColorSlot1920 : audit right21ShapeSlot 1920 128 = true := by decide +kernel

private theorem right21ColorSlot0N256 : audit right21ShapeSlot 0 256 = true :=
  @audit_join _ 0 128 128 right21ColorSlot0 right21ColorSlot128

private theorem right21ColorSlot256N256 : audit right21ShapeSlot 256 256 = true :=
  @audit_join _ 256 128 128 right21ColorSlot256 right21ColorSlot384

private theorem right21ColorSlot512N256 : audit right21ShapeSlot 512 256 = true :=
  @audit_join _ 512 128 128 right21ColorSlot512 right21ColorSlot640

private theorem right21ColorSlot768N256 : audit right21ShapeSlot 768 256 = true :=
  @audit_join _ 768 128 128 right21ColorSlot768 right21ColorSlot896

private theorem right21ColorSlot1024N256 : audit right21ShapeSlot 1024 256 = true :=
  @audit_join _ 1024 128 128 right21ColorSlot1024 right21ColorSlot1152

private theorem right21ColorSlot1280N256 : audit right21ShapeSlot 1280 256 = true :=
  @audit_join _ 1280 128 128 right21ColorSlot1280 right21ColorSlot1408

private theorem right21ColorSlot1536N256 : audit right21ShapeSlot 1536 256 = true :=
  @audit_join _ 1536 128 128 right21ColorSlot1536 right21ColorSlot1664

private theorem right21ColorSlot1792N256 : audit right21ShapeSlot 1792 256 = true :=
  @audit_join _ 1792 128 128 right21ColorSlot1792 right21ColorSlot1920

private theorem right21ColorSlot0N512 : audit right21ShapeSlot 0 512 = true :=
  @audit_join _ 0 256 256 right21ColorSlot0N256 right21ColorSlot256N256

private theorem right21ColorSlot512N512 : audit right21ShapeSlot 512 512 = true :=
  @audit_join _ 512 256 256 right21ColorSlot512N256 right21ColorSlot768N256

private theorem right21ColorSlot1024N512 : audit right21ShapeSlot 1024 512 = true :=
  @audit_join _ 1024 256 256 right21ColorSlot1024N256 right21ColorSlot1280N256

private theorem right21ColorSlot1536N512 : audit right21ShapeSlot 1536 512 = true :=
  @audit_join _ 1536 256 256 right21ColorSlot1536N256 right21ColorSlot1792N256

private theorem right21ColorSlot0N1024 : audit right21ShapeSlot 0 1024 = true :=
  @audit_join _ 0 512 512 right21ColorSlot0N512 right21ColorSlot512N512

private theorem right21ColorSlot1024N1024 : audit right21ShapeSlot 1024 1024 = true :=
  @audit_join _ 1024 512 512 right21ColorSlot1024N512 right21ColorSlot1536N512

private theorem right21ColorSlot0N2048 : audit right21ShapeSlot 0 2048 = true :=
  @audit_join _ 0 1024 1024 right21ColorSlot0N1024 right21ColorSlot1024N1024

theorem right21ColorSlots : ∀ i < 2^right21Products.bits, Products.colorSlot right21Products i = true :=
  fun i hi => ProductPhase.slot_sound (right21ShapeSlot_sound ShapeTables.pairsChecked (audit_at right21ColorSlot0N2048 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
