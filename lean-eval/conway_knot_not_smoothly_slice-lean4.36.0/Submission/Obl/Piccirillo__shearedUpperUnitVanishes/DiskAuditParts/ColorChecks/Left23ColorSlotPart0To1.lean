-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/ColorChecks/Left23ColorSlotPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhase

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left23ColorSlotPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23ColorSlotPart0At0 : audit left23ShapeSlot 0 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At128 : audit left23ShapeSlot 128 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At256 : audit left23ShapeSlot 256 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At384 : audit left23ShapeSlot 384 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At512 : audit left23ShapeSlot 512 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At640 : audit left23ShapeSlot 640 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At768 : audit left23ShapeSlot 768 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At896 : audit left23ShapeSlot 896 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1024 : audit left23ShapeSlot 1024 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1152 : audit left23ShapeSlot 1152 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1280 : audit left23ShapeSlot 1280 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1408 : audit left23ShapeSlot 1408 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1536 : audit left23ShapeSlot 1536 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1664 : audit left23ShapeSlot 1664 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1792 : audit left23ShapeSlot 1792 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At1920 : audit left23ShapeSlot 1920 128 = true := by decide +kernel

private theorem left23ColorSlotPart0At0Count256 : audit left23ShapeSlot 0 256 = true :=
  @audit_join _ 0 128 128 left23ColorSlotPart0At0 left23ColorSlotPart0At128

private theorem left23ColorSlotPart0At256Count256 : audit left23ShapeSlot 256 256 = true :=
  @audit_join _ 256 128 128 left23ColorSlotPart0At256 left23ColorSlotPart0At384

private theorem left23ColorSlotPart0At512Count256 : audit left23ShapeSlot 512 256 = true :=
  @audit_join _ 512 128 128 left23ColorSlotPart0At512 left23ColorSlotPart0At640

private theorem left23ColorSlotPart0At768Count256 : audit left23ShapeSlot 768 256 = true :=
  @audit_join _ 768 128 128 left23ColorSlotPart0At768 left23ColorSlotPart0At896

private theorem left23ColorSlotPart0At1024Count256 : audit left23ShapeSlot 1024 256 = true :=
  @audit_join _ 1024 128 128 left23ColorSlotPart0At1024 left23ColorSlotPart0At1152

private theorem left23ColorSlotPart0At1280Count256 : audit left23ShapeSlot 1280 256 = true :=
  @audit_join _ 1280 128 128 left23ColorSlotPart0At1280 left23ColorSlotPart0At1408

private theorem left23ColorSlotPart0At1536Count256 : audit left23ShapeSlot 1536 256 = true :=
  @audit_join _ 1536 128 128 left23ColorSlotPart0At1536 left23ColorSlotPart0At1664

private theorem left23ColorSlotPart0At1792Count256 : audit left23ShapeSlot 1792 256 = true :=
  @audit_join _ 1792 128 128 left23ColorSlotPart0At1792 left23ColorSlotPart0At1920

private theorem left23ColorSlotPart0At0Count512 : audit left23ShapeSlot 0 512 = true :=
  @audit_join _ 0 256 256 left23ColorSlotPart0At0Count256 left23ColorSlotPart0At256Count256

private theorem left23ColorSlotPart0At512Count512 : audit left23ShapeSlot 512 512 = true :=
  @audit_join _ 512 256 256 left23ColorSlotPart0At512Count256 left23ColorSlotPart0At768Count256

private theorem left23ColorSlotPart0At1024Count512 : audit left23ShapeSlot 1024 512 = true :=
  @audit_join _ 1024 256 256 left23ColorSlotPart0At1024Count256 left23ColorSlotPart0At1280Count256

private theorem left23ColorSlotPart0At1536Count512 : audit left23ShapeSlot 1536 512 = true :=
  @audit_join _ 1536 256 256 left23ColorSlotPart0At1536Count256 left23ColorSlotPart0At1792Count256

private theorem left23ColorSlotPart0At0Count1024 : audit left23ShapeSlot 0 1024 = true :=
  @audit_join _ 0 512 512 left23ColorSlotPart0At0Count512 left23ColorSlotPart0At512Count512

private theorem left23ColorSlotPart0At1024Count1024 : audit left23ShapeSlot 1024 1024 = true :=
  @audit_join _ 1024 512 512 left23ColorSlotPart0At1024Count512 left23ColorSlotPart0At1536Count512

theorem left23ColorSlotPart0 : audit left23ShapeSlot 0 2048 = true :=
  @audit_join _ 0 1024 1024 left23ColorSlotPart0At0Count1024 left23ColorSlotPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left23ColorSlotPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23ColorSlotPart1At2048 : audit left23ShapeSlot 2048 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2176 : audit left23ShapeSlot 2176 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2304 : audit left23ShapeSlot 2304 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2432 : audit left23ShapeSlot 2432 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2560 : audit left23ShapeSlot 2560 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2688 : audit left23ShapeSlot 2688 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2816 : audit left23ShapeSlot 2816 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2944 : audit left23ShapeSlot 2944 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3072 : audit left23ShapeSlot 3072 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3200 : audit left23ShapeSlot 3200 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3328 : audit left23ShapeSlot 3328 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3456 : audit left23ShapeSlot 3456 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3584 : audit left23ShapeSlot 3584 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3712 : audit left23ShapeSlot 3712 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3840 : audit left23ShapeSlot 3840 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At3968 : audit left23ShapeSlot 3968 128 = true := by decide +kernel

private theorem left23ColorSlotPart1At2048Count256 : audit left23ShapeSlot 2048 256 = true :=
  @audit_join _ 2048 128 128 left23ColorSlotPart1At2048 left23ColorSlotPart1At2176

private theorem left23ColorSlotPart1At2304Count256 : audit left23ShapeSlot 2304 256 = true :=
  @audit_join _ 2304 128 128 left23ColorSlotPart1At2304 left23ColorSlotPart1At2432

private theorem left23ColorSlotPart1At2560Count256 : audit left23ShapeSlot 2560 256 = true :=
  @audit_join _ 2560 128 128 left23ColorSlotPart1At2560 left23ColorSlotPart1At2688

private theorem left23ColorSlotPart1At2816Count256 : audit left23ShapeSlot 2816 256 = true :=
  @audit_join _ 2816 128 128 left23ColorSlotPart1At2816 left23ColorSlotPart1At2944

private theorem left23ColorSlotPart1At3072Count256 : audit left23ShapeSlot 3072 256 = true :=
  @audit_join _ 3072 128 128 left23ColorSlotPart1At3072 left23ColorSlotPart1At3200

private theorem left23ColorSlotPart1At3328Count256 : audit left23ShapeSlot 3328 256 = true :=
  @audit_join _ 3328 128 128 left23ColorSlotPart1At3328 left23ColorSlotPart1At3456

private theorem left23ColorSlotPart1At3584Count256 : audit left23ShapeSlot 3584 256 = true :=
  @audit_join _ 3584 128 128 left23ColorSlotPart1At3584 left23ColorSlotPart1At3712

private theorem left23ColorSlotPart1At3840Count256 : audit left23ShapeSlot 3840 256 = true :=
  @audit_join _ 3840 128 128 left23ColorSlotPart1At3840 left23ColorSlotPart1At3968

private theorem left23ColorSlotPart1At2048Count512 : audit left23ShapeSlot 2048 512 = true :=
  @audit_join _ 2048 256 256 left23ColorSlotPart1At2048Count256 left23ColorSlotPart1At2304Count256

private theorem left23ColorSlotPart1At2560Count512 : audit left23ShapeSlot 2560 512 = true :=
  @audit_join _ 2560 256 256 left23ColorSlotPart1At2560Count256 left23ColorSlotPart1At2816Count256

private theorem left23ColorSlotPart1At3072Count512 : audit left23ShapeSlot 3072 512 = true :=
  @audit_join _ 3072 256 256 left23ColorSlotPart1At3072Count256 left23ColorSlotPart1At3328Count256

private theorem left23ColorSlotPart1At3584Count512 : audit left23ShapeSlot 3584 512 = true :=
  @audit_join _ 3584 256 256 left23ColorSlotPart1At3584Count256 left23ColorSlotPart1At3840Count256

private theorem left23ColorSlotPart1At2048Count1024 : audit left23ShapeSlot 2048 1024 = true :=
  @audit_join _ 2048 512 512 left23ColorSlotPart1At2048Count512 left23ColorSlotPart1At2560Count512

private theorem left23ColorSlotPart1At3072Count1024 : audit left23ShapeSlot 3072 1024 = true :=
  @audit_join _ 3072 512 512 left23ColorSlotPart1At3072Count512 left23ColorSlotPart1At3584Count512

theorem left23ColorSlotPart1 : audit left23ShapeSlot 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left23ColorSlotPart1At2048Count1024 left23ColorSlotPart1At3072Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
