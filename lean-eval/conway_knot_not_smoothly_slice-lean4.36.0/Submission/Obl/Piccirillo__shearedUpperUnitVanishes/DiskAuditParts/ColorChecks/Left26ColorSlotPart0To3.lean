-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/ColorChecks/Left26ColorSlotPart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductShapeRefs.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ProductPhase

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left26ColorSlotPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26ColorSlotPart0At0 : audit left26ShapeSlot 0 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At128 : audit left26ShapeSlot 128 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At256 : audit left26ShapeSlot 256 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At384 : audit left26ShapeSlot 384 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At512 : audit left26ShapeSlot 512 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At640 : audit left26ShapeSlot 640 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At768 : audit left26ShapeSlot 768 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At896 : audit left26ShapeSlot 896 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1024 : audit left26ShapeSlot 1024 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1152 : audit left26ShapeSlot 1152 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1280 : audit left26ShapeSlot 1280 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1408 : audit left26ShapeSlot 1408 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1536 : audit left26ShapeSlot 1536 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1664 : audit left26ShapeSlot 1664 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1792 : audit left26ShapeSlot 1792 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At1920 : audit left26ShapeSlot 1920 128 = true := by decide +kernel

private theorem left26ColorSlotPart0At0Count256 : audit left26ShapeSlot 0 256 = true :=
  @audit_join _ 0 128 128 left26ColorSlotPart0At0 left26ColorSlotPart0At128

private theorem left26ColorSlotPart0At256Count256 : audit left26ShapeSlot 256 256 = true :=
  @audit_join _ 256 128 128 left26ColorSlotPart0At256 left26ColorSlotPart0At384

private theorem left26ColorSlotPart0At512Count256 : audit left26ShapeSlot 512 256 = true :=
  @audit_join _ 512 128 128 left26ColorSlotPart0At512 left26ColorSlotPart0At640

private theorem left26ColorSlotPart0At768Count256 : audit left26ShapeSlot 768 256 = true :=
  @audit_join _ 768 128 128 left26ColorSlotPart0At768 left26ColorSlotPart0At896

private theorem left26ColorSlotPart0At1024Count256 : audit left26ShapeSlot 1024 256 = true :=
  @audit_join _ 1024 128 128 left26ColorSlotPart0At1024 left26ColorSlotPart0At1152

private theorem left26ColorSlotPart0At1280Count256 : audit left26ShapeSlot 1280 256 = true :=
  @audit_join _ 1280 128 128 left26ColorSlotPart0At1280 left26ColorSlotPart0At1408

private theorem left26ColorSlotPart0At1536Count256 : audit left26ShapeSlot 1536 256 = true :=
  @audit_join _ 1536 128 128 left26ColorSlotPart0At1536 left26ColorSlotPart0At1664

private theorem left26ColorSlotPart0At1792Count256 : audit left26ShapeSlot 1792 256 = true :=
  @audit_join _ 1792 128 128 left26ColorSlotPart0At1792 left26ColorSlotPart0At1920

private theorem left26ColorSlotPart0At0Count512 : audit left26ShapeSlot 0 512 = true :=
  @audit_join _ 0 256 256 left26ColorSlotPart0At0Count256 left26ColorSlotPart0At256Count256

private theorem left26ColorSlotPart0At512Count512 : audit left26ShapeSlot 512 512 = true :=
  @audit_join _ 512 256 256 left26ColorSlotPart0At512Count256 left26ColorSlotPart0At768Count256

private theorem left26ColorSlotPart0At1024Count512 : audit left26ShapeSlot 1024 512 = true :=
  @audit_join _ 1024 256 256 left26ColorSlotPart0At1024Count256 left26ColorSlotPart0At1280Count256

private theorem left26ColorSlotPart0At1536Count512 : audit left26ShapeSlot 1536 512 = true :=
  @audit_join _ 1536 256 256 left26ColorSlotPart0At1536Count256 left26ColorSlotPart0At1792Count256

private theorem left26ColorSlotPart0At0Count1024 : audit left26ShapeSlot 0 1024 = true :=
  @audit_join _ 0 512 512 left26ColorSlotPart0At0Count512 left26ColorSlotPart0At512Count512

private theorem left26ColorSlotPart0At1024Count1024 : audit left26ShapeSlot 1024 1024 = true :=
  @audit_join _ 1024 512 512 left26ColorSlotPart0At1024Count512 left26ColorSlotPart0At1536Count512

theorem left26ColorSlotPart0 : audit left26ShapeSlot 0 2048 = true :=
  @audit_join _ 0 1024 1024 left26ColorSlotPart0At0Count1024 left26ColorSlotPart0At1024Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left26ColorSlotPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26ColorSlotPart1At2048 : audit left26ShapeSlot 2048 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2176 : audit left26ShapeSlot 2176 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2304 : audit left26ShapeSlot 2304 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2432 : audit left26ShapeSlot 2432 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2560 : audit left26ShapeSlot 2560 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2688 : audit left26ShapeSlot 2688 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2816 : audit left26ShapeSlot 2816 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2944 : audit left26ShapeSlot 2944 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3072 : audit left26ShapeSlot 3072 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3200 : audit left26ShapeSlot 3200 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3328 : audit left26ShapeSlot 3328 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3456 : audit left26ShapeSlot 3456 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3584 : audit left26ShapeSlot 3584 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3712 : audit left26ShapeSlot 3712 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3840 : audit left26ShapeSlot 3840 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At3968 : audit left26ShapeSlot 3968 128 = true := by decide +kernel

private theorem left26ColorSlotPart1At2048Count256 : audit left26ShapeSlot 2048 256 = true :=
  @audit_join _ 2048 128 128 left26ColorSlotPart1At2048 left26ColorSlotPart1At2176

private theorem left26ColorSlotPart1At2304Count256 : audit left26ShapeSlot 2304 256 = true :=
  @audit_join _ 2304 128 128 left26ColorSlotPart1At2304 left26ColorSlotPart1At2432

private theorem left26ColorSlotPart1At2560Count256 : audit left26ShapeSlot 2560 256 = true :=
  @audit_join _ 2560 128 128 left26ColorSlotPart1At2560 left26ColorSlotPart1At2688

private theorem left26ColorSlotPart1At2816Count256 : audit left26ShapeSlot 2816 256 = true :=
  @audit_join _ 2816 128 128 left26ColorSlotPart1At2816 left26ColorSlotPart1At2944

private theorem left26ColorSlotPart1At3072Count256 : audit left26ShapeSlot 3072 256 = true :=
  @audit_join _ 3072 128 128 left26ColorSlotPart1At3072 left26ColorSlotPart1At3200

private theorem left26ColorSlotPart1At3328Count256 : audit left26ShapeSlot 3328 256 = true :=
  @audit_join _ 3328 128 128 left26ColorSlotPart1At3328 left26ColorSlotPart1At3456

private theorem left26ColorSlotPart1At3584Count256 : audit left26ShapeSlot 3584 256 = true :=
  @audit_join _ 3584 128 128 left26ColorSlotPart1At3584 left26ColorSlotPart1At3712

private theorem left26ColorSlotPart1At3840Count256 : audit left26ShapeSlot 3840 256 = true :=
  @audit_join _ 3840 128 128 left26ColorSlotPart1At3840 left26ColorSlotPart1At3968

private theorem left26ColorSlotPart1At2048Count512 : audit left26ShapeSlot 2048 512 = true :=
  @audit_join _ 2048 256 256 left26ColorSlotPart1At2048Count256 left26ColorSlotPart1At2304Count256

private theorem left26ColorSlotPart1At2560Count512 : audit left26ShapeSlot 2560 512 = true :=
  @audit_join _ 2560 256 256 left26ColorSlotPart1At2560Count256 left26ColorSlotPart1At2816Count256

private theorem left26ColorSlotPart1At3072Count512 : audit left26ShapeSlot 3072 512 = true :=
  @audit_join _ 3072 256 256 left26ColorSlotPart1At3072Count256 left26ColorSlotPart1At3328Count256

private theorem left26ColorSlotPart1At3584Count512 : audit left26ShapeSlot 3584 512 = true :=
  @audit_join _ 3584 256 256 left26ColorSlotPart1At3584Count256 left26ColorSlotPart1At3840Count256

private theorem left26ColorSlotPart1At2048Count1024 : audit left26ShapeSlot 2048 1024 = true :=
  @audit_join _ 2048 512 512 left26ColorSlotPart1At2048Count512 left26ColorSlotPart1At2560Count512

private theorem left26ColorSlotPart1At3072Count1024 : audit left26ShapeSlot 3072 1024 = true :=
  @audit_join _ 3072 512 512 left26ColorSlotPart1At3072Count512 left26ColorSlotPart1At3584Count512

theorem left26ColorSlotPart1 : audit left26ShapeSlot 2048 2048 = true :=
  @audit_join _ 2048 1024 1024 left26ColorSlotPart1At2048Count1024 left26ColorSlotPart1At3072Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left26ColorSlotPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26ColorSlotPart2At4096 : audit left26ShapeSlot 4096 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4224 : audit left26ShapeSlot 4224 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4352 : audit left26ShapeSlot 4352 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4480 : audit left26ShapeSlot 4480 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4608 : audit left26ShapeSlot 4608 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4736 : audit left26ShapeSlot 4736 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4864 : audit left26ShapeSlot 4864 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4992 : audit left26ShapeSlot 4992 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5120 : audit left26ShapeSlot 5120 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5248 : audit left26ShapeSlot 5248 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5376 : audit left26ShapeSlot 5376 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5504 : audit left26ShapeSlot 5504 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5632 : audit left26ShapeSlot 5632 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5760 : audit left26ShapeSlot 5760 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At5888 : audit left26ShapeSlot 5888 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At6016 : audit left26ShapeSlot 6016 128 = true := by decide +kernel

private theorem left26ColorSlotPart2At4096Count256 : audit left26ShapeSlot 4096 256 = true :=
  @audit_join _ 4096 128 128 left26ColorSlotPart2At4096 left26ColorSlotPart2At4224

private theorem left26ColorSlotPart2At4352Count256 : audit left26ShapeSlot 4352 256 = true :=
  @audit_join _ 4352 128 128 left26ColorSlotPart2At4352 left26ColorSlotPart2At4480

private theorem left26ColorSlotPart2At4608Count256 : audit left26ShapeSlot 4608 256 = true :=
  @audit_join _ 4608 128 128 left26ColorSlotPart2At4608 left26ColorSlotPart2At4736

private theorem left26ColorSlotPart2At4864Count256 : audit left26ShapeSlot 4864 256 = true :=
  @audit_join _ 4864 128 128 left26ColorSlotPart2At4864 left26ColorSlotPart2At4992

private theorem left26ColorSlotPart2At5120Count256 : audit left26ShapeSlot 5120 256 = true :=
  @audit_join _ 5120 128 128 left26ColorSlotPart2At5120 left26ColorSlotPart2At5248

private theorem left26ColorSlotPart2At5376Count256 : audit left26ShapeSlot 5376 256 = true :=
  @audit_join _ 5376 128 128 left26ColorSlotPart2At5376 left26ColorSlotPart2At5504

private theorem left26ColorSlotPart2At5632Count256 : audit left26ShapeSlot 5632 256 = true :=
  @audit_join _ 5632 128 128 left26ColorSlotPart2At5632 left26ColorSlotPart2At5760

private theorem left26ColorSlotPart2At5888Count256 : audit left26ShapeSlot 5888 256 = true :=
  @audit_join _ 5888 128 128 left26ColorSlotPart2At5888 left26ColorSlotPart2At6016

private theorem left26ColorSlotPart2At4096Count512 : audit left26ShapeSlot 4096 512 = true :=
  @audit_join _ 4096 256 256 left26ColorSlotPart2At4096Count256 left26ColorSlotPart2At4352Count256

private theorem left26ColorSlotPart2At4608Count512 : audit left26ShapeSlot 4608 512 = true :=
  @audit_join _ 4608 256 256 left26ColorSlotPart2At4608Count256 left26ColorSlotPart2At4864Count256

private theorem left26ColorSlotPart2At5120Count512 : audit left26ShapeSlot 5120 512 = true :=
  @audit_join _ 5120 256 256 left26ColorSlotPart2At5120Count256 left26ColorSlotPart2At5376Count256

private theorem left26ColorSlotPart2At5632Count512 : audit left26ShapeSlot 5632 512 = true :=
  @audit_join _ 5632 256 256 left26ColorSlotPart2At5632Count256 left26ColorSlotPart2At5888Count256

private theorem left26ColorSlotPart2At4096Count1024 : audit left26ShapeSlot 4096 1024 = true :=
  @audit_join _ 4096 512 512 left26ColorSlotPart2At4096Count512 left26ColorSlotPart2At4608Count512

private theorem left26ColorSlotPart2At5120Count1024 : audit left26ShapeSlot 5120 1024 = true :=
  @audit_join _ 5120 512 512 left26ColorSlotPart2At5120Count512 left26ColorSlotPart2At5632Count512

theorem left26ColorSlotPart2 : audit left26ShapeSlot 4096 2048 = true :=
  @audit_join _ 4096 1024 1024 left26ColorSlotPart2At4096Count1024 left26ColorSlotPart2At5120Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/ColorChecks/Left26ColorSlotPart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26ColorSlotPart3At6144 : audit left26ShapeSlot 6144 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6272 : audit left26ShapeSlot 6272 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6400 : audit left26ShapeSlot 6400 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6528 : audit left26ShapeSlot 6528 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6656 : audit left26ShapeSlot 6656 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6784 : audit left26ShapeSlot 6784 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6912 : audit left26ShapeSlot 6912 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7040 : audit left26ShapeSlot 7040 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7168 : audit left26ShapeSlot 7168 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7296 : audit left26ShapeSlot 7296 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7424 : audit left26ShapeSlot 7424 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7552 : audit left26ShapeSlot 7552 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7680 : audit left26ShapeSlot 7680 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7808 : audit left26ShapeSlot 7808 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At7936 : audit left26ShapeSlot 7936 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At8064 : audit left26ShapeSlot 8064 128 = true := by decide +kernel

private theorem left26ColorSlotPart3At6144Count256 : audit left26ShapeSlot 6144 256 = true :=
  @audit_join _ 6144 128 128 left26ColorSlotPart3At6144 left26ColorSlotPart3At6272

private theorem left26ColorSlotPart3At6400Count256 : audit left26ShapeSlot 6400 256 = true :=
  @audit_join _ 6400 128 128 left26ColorSlotPart3At6400 left26ColorSlotPart3At6528

private theorem left26ColorSlotPart3At6656Count256 : audit left26ShapeSlot 6656 256 = true :=
  @audit_join _ 6656 128 128 left26ColorSlotPart3At6656 left26ColorSlotPart3At6784

private theorem left26ColorSlotPart3At6912Count256 : audit left26ShapeSlot 6912 256 = true :=
  @audit_join _ 6912 128 128 left26ColorSlotPart3At6912 left26ColorSlotPart3At7040

private theorem left26ColorSlotPart3At7168Count256 : audit left26ShapeSlot 7168 256 = true :=
  @audit_join _ 7168 128 128 left26ColorSlotPart3At7168 left26ColorSlotPart3At7296

private theorem left26ColorSlotPart3At7424Count256 : audit left26ShapeSlot 7424 256 = true :=
  @audit_join _ 7424 128 128 left26ColorSlotPart3At7424 left26ColorSlotPart3At7552

private theorem left26ColorSlotPart3At7680Count256 : audit left26ShapeSlot 7680 256 = true :=
  @audit_join _ 7680 128 128 left26ColorSlotPart3At7680 left26ColorSlotPart3At7808

private theorem left26ColorSlotPart3At7936Count256 : audit left26ShapeSlot 7936 256 = true :=
  @audit_join _ 7936 128 128 left26ColorSlotPart3At7936 left26ColorSlotPart3At8064

private theorem left26ColorSlotPart3At6144Count512 : audit left26ShapeSlot 6144 512 = true :=
  @audit_join _ 6144 256 256 left26ColorSlotPart3At6144Count256 left26ColorSlotPart3At6400Count256

private theorem left26ColorSlotPart3At6656Count512 : audit left26ShapeSlot 6656 512 = true :=
  @audit_join _ 6656 256 256 left26ColorSlotPart3At6656Count256 left26ColorSlotPart3At6912Count256

private theorem left26ColorSlotPart3At7168Count512 : audit left26ShapeSlot 7168 512 = true :=
  @audit_join _ 7168 256 256 left26ColorSlotPart3At7168Count256 left26ColorSlotPart3At7424Count256

private theorem left26ColorSlotPart3At7680Count512 : audit left26ShapeSlot 7680 512 = true :=
  @audit_join _ 7680 256 256 left26ColorSlotPart3At7680Count256 left26ColorSlotPart3At7936Count256

private theorem left26ColorSlotPart3At6144Count1024 : audit left26ShapeSlot 6144 1024 = true :=
  @audit_join _ 6144 512 512 left26ColorSlotPart3At6144Count512 left26ColorSlotPart3At6656Count512

private theorem left26ColorSlotPart3At7168Count1024 : audit left26ShapeSlot 7168 1024 = true :=
  @audit_join _ 7168 512 512 left26ColorSlotPart3At7168Count512 left26ColorSlotPart3At7680Count512

theorem left26ColorSlotPart3 : audit left26ShapeSlot 6144 2048 = true :=
  @audit_join _ 6144 1024 1024 left26ColorSlotPart3At6144Count1024 left26ColorSlotPart3At7168Count1024

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
