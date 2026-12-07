-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskColorChecks/Left18.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ShapeTables.Verified
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhaseLaws

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskColorChecks/Left18.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem left18ColorSlot0 : audit left18ShapeSlot 0 128 = true := by decide +kernel

private theorem left18ColorSlot128 : audit left18ShapeSlot 128 128 = true := by decide +kernel

private theorem left18ColorSlot256 : audit left18ShapeSlot 256 128 = true := by decide +kernel

private theorem left18ColorSlot384 : audit left18ShapeSlot 384 128 = true := by decide +kernel

private theorem left18ColorSlot512 : audit left18ShapeSlot 512 128 = true := by decide +kernel

private theorem left18ColorSlot640 : audit left18ShapeSlot 640 128 = true := by decide +kernel

private theorem left18ColorSlot768 : audit left18ShapeSlot 768 128 = true := by decide +kernel

private theorem left18ColorSlot896 : audit left18ShapeSlot 896 128 = true := by decide +kernel

private theorem left18ColorSlot1024 : audit left18ShapeSlot 1024 128 = true := by decide +kernel

private theorem left18ColorSlot1152 : audit left18ShapeSlot 1152 128 = true := by decide +kernel

private theorem left18ColorSlot1280 : audit left18ShapeSlot 1280 128 = true := by decide +kernel

private theorem left18ColorSlot1408 : audit left18ShapeSlot 1408 128 = true := by decide +kernel

private theorem left18ColorSlot1536 : audit left18ShapeSlot 1536 128 = true := by decide +kernel

private theorem left18ColorSlot1664 : audit left18ShapeSlot 1664 128 = true := by decide +kernel

private theorem left18ColorSlot1792 : audit left18ShapeSlot 1792 128 = true := by decide +kernel

private theorem left18ColorSlot1920 : audit left18ShapeSlot 1920 128 = true := by decide +kernel

private theorem left18ColorSlot0N256 : audit left18ShapeSlot 0 256 = true :=
  @audit_join _ 0 128 128 left18ColorSlot0 left18ColorSlot128

private theorem left18ColorSlot256N256 : audit left18ShapeSlot 256 256 = true :=
  @audit_join _ 256 128 128 left18ColorSlot256 left18ColorSlot384

private theorem left18ColorSlot512N256 : audit left18ShapeSlot 512 256 = true :=
  @audit_join _ 512 128 128 left18ColorSlot512 left18ColorSlot640

private theorem left18ColorSlot768N256 : audit left18ShapeSlot 768 256 = true :=
  @audit_join _ 768 128 128 left18ColorSlot768 left18ColorSlot896

private theorem left18ColorSlot1024N256 : audit left18ShapeSlot 1024 256 = true :=
  @audit_join _ 1024 128 128 left18ColorSlot1024 left18ColorSlot1152

private theorem left18ColorSlot1280N256 : audit left18ShapeSlot 1280 256 = true :=
  @audit_join _ 1280 128 128 left18ColorSlot1280 left18ColorSlot1408

private theorem left18ColorSlot1536N256 : audit left18ShapeSlot 1536 256 = true :=
  @audit_join _ 1536 128 128 left18ColorSlot1536 left18ColorSlot1664

private theorem left18ColorSlot1792N256 : audit left18ShapeSlot 1792 256 = true :=
  @audit_join _ 1792 128 128 left18ColorSlot1792 left18ColorSlot1920

private theorem left18ColorSlot0N512 : audit left18ShapeSlot 0 512 = true :=
  @audit_join _ 0 256 256 left18ColorSlot0N256 left18ColorSlot256N256

private theorem left18ColorSlot512N512 : audit left18ShapeSlot 512 512 = true :=
  @audit_join _ 512 256 256 left18ColorSlot512N256 left18ColorSlot768N256

private theorem left18ColorSlot1024N512 : audit left18ShapeSlot 1024 512 = true :=
  @audit_join _ 1024 256 256 left18ColorSlot1024N256 left18ColorSlot1280N256

private theorem left18ColorSlot1536N512 : audit left18ShapeSlot 1536 512 = true :=
  @audit_join _ 1536 256 256 left18ColorSlot1536N256 left18ColorSlot1792N256

private theorem left18ColorSlot0N1024 : audit left18ShapeSlot 0 1024 = true :=
  @audit_join _ 0 512 512 left18ColorSlot0N512 left18ColorSlot512N512

private theorem left18ColorSlot1024N1024 : audit left18ShapeSlot 1024 1024 = true :=
  @audit_join _ 1024 512 512 left18ColorSlot1024N512 left18ColorSlot1536N512

private theorem left18ColorSlot0N2048 : audit left18ShapeSlot 0 2048 = true :=
  @audit_join _ 0 1024 1024 left18ColorSlot0N1024 left18ColorSlot1024N1024

theorem left18ColorSlots : ∀ i < 2^left18Products.bits, Products.colorSlot left18Products i = true :=
  fun i hi => ProductPhase.slot_sound (left18ShapeSlot_sound ShapeTables.pairsChecked (audit_at left18ColorSlot0N2048 (Nat.zero_le i) hi))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
