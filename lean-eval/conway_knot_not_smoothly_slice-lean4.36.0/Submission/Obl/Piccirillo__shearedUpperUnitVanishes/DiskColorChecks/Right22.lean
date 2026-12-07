-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Right22.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Right22.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem right22ColorSlot0 : audit right22ShapeSlot 0 128 = true := by decide +kernel

private theorem right22ColorSlot128 : audit right22ShapeSlot 128 128 = true := by decide +kernel

private theorem right22ColorSlot256 : audit right22ShapeSlot 256 128 = true := by decide +kernel

private theorem right22ColorSlot384 : audit right22ShapeSlot 384 128 = true := by decide +kernel

private theorem right22ColorSlot512 : audit right22ShapeSlot 512 128 = true := by decide +kernel

private theorem right22ColorSlot640 : audit right22ShapeSlot 640 128 = true := by decide +kernel

private theorem right22ColorSlot768 : audit right22ShapeSlot 768 128 = true := by decide +kernel

private theorem right22ColorSlot896 : audit right22ShapeSlot 896 128 = true := by decide +kernel

private theorem right22ColorSlot1024 : audit right22ShapeSlot 1024 128 = true := by decide +kernel

private theorem right22ColorSlot1152 : audit right22ShapeSlot 1152 128 = true := by decide +kernel

private theorem right22ColorSlot1280 : audit right22ShapeSlot 1280 128 = true := by decide +kernel

private theorem right22ColorSlot1408 : audit right22ShapeSlot 1408 128 = true := by decide +kernel

private theorem right22ColorSlot1536 : audit right22ShapeSlot 1536 128 = true := by decide +kernel

private theorem right22ColorSlot1664 : audit right22ShapeSlot 1664 128 = true := by decide +kernel

private theorem right22ColorSlot1792 : audit right22ShapeSlot 1792 128 = true := by decide +kernel

private theorem right22ColorSlot1920 : audit right22ShapeSlot 1920 128 = true := by decide +kernel

private theorem right22ColorSlot0N256 : audit right22ShapeSlot 0 256 = true :=
  @audit_join _ 0 128 128 right22ColorSlot0 right22ColorSlot128

private theorem right22ColorSlot256N256 : audit right22ShapeSlot 256 256 = true :=
  @audit_join _ 256 128 128 right22ColorSlot256 right22ColorSlot384

private theorem right22ColorSlot512N256 : audit right22ShapeSlot 512 256 = true :=
  @audit_join _ 512 128 128 right22ColorSlot512 right22ColorSlot640

private theorem right22ColorSlot768N256 : audit right22ShapeSlot 768 256 = true :=
  @audit_join _ 768 128 128 right22ColorSlot768 right22ColorSlot896

private theorem right22ColorSlot1024N256 : audit right22ShapeSlot 1024 256 = true :=
  @audit_join _ 1024 128 128 right22ColorSlot1024 right22ColorSlot1152

private theorem right22ColorSlot1280N256 : audit right22ShapeSlot 1280 256 = true :=
  @audit_join _ 1280 128 128 right22ColorSlot1280 right22ColorSlot1408

private theorem right22ColorSlot1536N256 : audit right22ShapeSlot 1536 256 = true :=
  @audit_join _ 1536 128 128 right22ColorSlot1536 right22ColorSlot1664

private theorem right22ColorSlot1792N256 : audit right22ShapeSlot 1792 256 = true :=
  @audit_join _ 1792 128 128 right22ColorSlot1792 right22ColorSlot1920

private theorem right22ColorSlot0N512 : audit right22ShapeSlot 0 512 = true :=
  @audit_join _ 0 256 256 right22ColorSlot0N256 right22ColorSlot256N256

private theorem right22ColorSlot512N512 : audit right22ShapeSlot 512 512 = true :=
  @audit_join _ 512 256 256 right22ColorSlot512N256 right22ColorSlot768N256

private theorem right22ColorSlot1024N512 : audit right22ShapeSlot 1024 512 = true :=
  @audit_join _ 1024 256 256 right22ColorSlot1024N256 right22ColorSlot1280N256

private theorem right22ColorSlot1536N512 : audit right22ShapeSlot 1536 512 = true :=
  @audit_join _ 1536 256 256 right22ColorSlot1536N256 right22ColorSlot1792N256

private theorem right22ColorSlot0N1024 : audit right22ShapeSlot 0 1024 = true :=
  @audit_join _ 0 512 512 right22ColorSlot0N512 right22ColorSlot512N512

private theorem right22ColorSlot1024N1024 : audit right22ShapeSlot 1024 1024 = true :=
  @audit_join _ 1024 512 512 right22ColorSlot1024N512 right22ColorSlot1536N512

private theorem right22ColorSlot0N2048 : audit right22ShapeSlot 0 2048 = true :=
  @audit_join _ 0 1024 1024 right22ColorSlot0N1024 right22ColorSlot1024N1024

theorem right22ColorSlots : ∀ i < 2^right22Products.bits, Products.colorSlot right22Products i = true :=
  fun i hi => ProductPhase.slot_sound (right22ShapeSlot_sound ShapeTables.pairsChecked (audit_at right22ColorSlot0N2048 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
