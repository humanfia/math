-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right23.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right23.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right23ColorSlot0 : audit right23ShapeSlot 0 128 = true := by decide +kernel

private theorem right23ColorSlot128 : audit right23ShapeSlot 128 128 = true := by decide +kernel

private theorem right23ColorSlot256 : audit right23ShapeSlot 256 128 = true := by decide +kernel

private theorem right23ColorSlot384 : audit right23ShapeSlot 384 128 = true := by decide +kernel

private theorem right23ColorSlot512 : audit right23ShapeSlot 512 128 = true := by decide +kernel

private theorem right23ColorSlot640 : audit right23ShapeSlot 640 128 = true := by decide +kernel

private theorem right23ColorSlot768 : audit right23ShapeSlot 768 128 = true := by decide +kernel

private theorem right23ColorSlot896 : audit right23ShapeSlot 896 128 = true := by decide +kernel

private theorem right23ColorSlot1024 : audit right23ShapeSlot 1024 128 = true := by decide +kernel

private theorem right23ColorSlot1152 : audit right23ShapeSlot 1152 128 = true := by decide +kernel

private theorem right23ColorSlot1280 : audit right23ShapeSlot 1280 128 = true := by decide +kernel

private theorem right23ColorSlot1408 : audit right23ShapeSlot 1408 128 = true := by decide +kernel

private theorem right23ColorSlot1536 : audit right23ShapeSlot 1536 128 = true := by decide +kernel

private theorem right23ColorSlot1664 : audit right23ShapeSlot 1664 128 = true := by decide +kernel

private theorem right23ColorSlot1792 : audit right23ShapeSlot 1792 128 = true := by decide +kernel

private theorem right23ColorSlot1920 : audit right23ShapeSlot 1920 128 = true := by decide +kernel

private theorem right23ColorSlot0N256 : audit right23ShapeSlot 0 256 = true :=
  @audit_join _ 0 128 128 right23ColorSlot0 right23ColorSlot128

private theorem right23ColorSlot256N256 : audit right23ShapeSlot 256 256 = true :=
  @audit_join _ 256 128 128 right23ColorSlot256 right23ColorSlot384

private theorem right23ColorSlot512N256 : audit right23ShapeSlot 512 256 = true :=
  @audit_join _ 512 128 128 right23ColorSlot512 right23ColorSlot640

private theorem right23ColorSlot768N256 : audit right23ShapeSlot 768 256 = true :=
  @audit_join _ 768 128 128 right23ColorSlot768 right23ColorSlot896

private theorem right23ColorSlot1024N256 : audit right23ShapeSlot 1024 256 = true :=
  @audit_join _ 1024 128 128 right23ColorSlot1024 right23ColorSlot1152

private theorem right23ColorSlot1280N256 : audit right23ShapeSlot 1280 256 = true :=
  @audit_join _ 1280 128 128 right23ColorSlot1280 right23ColorSlot1408

private theorem right23ColorSlot1536N256 : audit right23ShapeSlot 1536 256 = true :=
  @audit_join _ 1536 128 128 right23ColorSlot1536 right23ColorSlot1664

private theorem right23ColorSlot1792N256 : audit right23ShapeSlot 1792 256 = true :=
  @audit_join _ 1792 128 128 right23ColorSlot1792 right23ColorSlot1920

private theorem right23ColorSlot0N512 : audit right23ShapeSlot 0 512 = true :=
  @audit_join _ 0 256 256 right23ColorSlot0N256 right23ColorSlot256N256

private theorem right23ColorSlot512N512 : audit right23ShapeSlot 512 512 = true :=
  @audit_join _ 512 256 256 right23ColorSlot512N256 right23ColorSlot768N256

private theorem right23ColorSlot1024N512 : audit right23ShapeSlot 1024 512 = true :=
  @audit_join _ 1024 256 256 right23ColorSlot1024N256 right23ColorSlot1280N256

private theorem right23ColorSlot1536N512 : audit right23ShapeSlot 1536 512 = true :=
  @audit_join _ 1536 256 256 right23ColorSlot1536N256 right23ColorSlot1792N256

private theorem right23ColorSlot0N1024 : audit right23ShapeSlot 0 1024 = true :=
  @audit_join _ 0 512 512 right23ColorSlot0N512 right23ColorSlot512N512

private theorem right23ColorSlot1024N1024 : audit right23ShapeSlot 1024 1024 = true :=
  @audit_join _ 1024 512 512 right23ColorSlot1024N512 right23ColorSlot1536N512

private theorem right23ColorSlot0N2048 : audit right23ShapeSlot 0 2048 = true :=
  @audit_join _ 0 1024 1024 right23ColorSlot0N1024 right23ColorSlot1024N1024

theorem right23ColorSlots : ∀ i < 2^right23Products.bits, Products.colorSlot right23Products i = true :=
  fun i hi => ProductPhase.slot_sound (right23ShapeSlot_sound ShapeTables.pairsChecked (audit_at right23ColorSlot0N2048 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
