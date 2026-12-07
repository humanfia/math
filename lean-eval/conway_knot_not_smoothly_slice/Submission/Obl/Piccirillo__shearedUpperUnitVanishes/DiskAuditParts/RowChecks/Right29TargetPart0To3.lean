-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right29TargetPart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right29TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29TargetPart0At0 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 0 64 = true := by decide +kernel

private theorem right29TargetPart0At64 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 64 64 = true := by decide +kernel

private theorem right29TargetPart0At128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 128 64 = true := by decide +kernel

private theorem right29TargetPart0At192 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 192 64 = true := by decide +kernel

private theorem right29TargetPart0At256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 256 64 = true := by decide +kernel

private theorem right29TargetPart0At320 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 320 64 = true := by decide +kernel

private theorem right29TargetPart0At384 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 384 64 = true := by decide +kernel

private theorem right29TargetPart0At448 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 448 64 = true := by decide +kernel

private theorem right29TargetPart0At0Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right29TargetPart0At0 right29TargetPart0At64

private theorem right29TargetPart0At128Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right29TargetPart0At128 right29TargetPart0At192

private theorem right29TargetPart0At256Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 256 128 = true :=
  @audit_join _ 256 64 64 right29TargetPart0At256 right29TargetPart0At320

private theorem right29TargetPart0At384Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 384 128 = true :=
  @audit_join _ 384 64 64 right29TargetPart0At384 right29TargetPart0At448

private theorem right29TargetPart0At0Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right29TargetPart0At0Count128 right29TargetPart0At128Count128

private theorem right29TargetPart0At256Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 256 256 = true :=
  @audit_join _ 256 128 128 right29TargetPart0At256Count128 right29TargetPart0At384Count128

theorem right29TargetPart0 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right29TargetPart0At0Count256 right29TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right29TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29TargetPart1At512 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 512 64 = true := by decide +kernel

private theorem right29TargetPart1At576 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 576 64 = true := by decide +kernel

private theorem right29TargetPart1At640 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 640 64 = true := by decide +kernel

private theorem right29TargetPart1At704 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 704 64 = true := by decide +kernel

private theorem right29TargetPart1At768 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 768 64 = true := by decide +kernel

private theorem right29TargetPart1At832 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 832 64 = true := by decide +kernel

private theorem right29TargetPart1At896 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 896 64 = true := by decide +kernel

private theorem right29TargetPart1At960 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 960 64 = true := by decide +kernel

private theorem right29TargetPart1At512Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 512 128 = true :=
  @audit_join _ 512 64 64 right29TargetPart1At512 right29TargetPart1At576

private theorem right29TargetPart1At640Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 640 128 = true :=
  @audit_join _ 640 64 64 right29TargetPart1At640 right29TargetPart1At704

private theorem right29TargetPart1At768Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 768 128 = true :=
  @audit_join _ 768 64 64 right29TargetPart1At768 right29TargetPart1At832

private theorem right29TargetPart1At896Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 896 128 = true :=
  @audit_join _ 896 64 64 right29TargetPart1At896 right29TargetPart1At960

private theorem right29TargetPart1At512Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 512 256 = true :=
  @audit_join _ 512 128 128 right29TargetPart1At512Count128 right29TargetPart1At640Count128

private theorem right29TargetPart1At768Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 768 256 = true :=
  @audit_join _ 768 128 128 right29TargetPart1At768Count128 right29TargetPart1At896Count128

theorem right29TargetPart1 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right29TargetPart1At512Count256 right29TargetPart1At768Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right29TargetPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29TargetPart2At1024 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1024 64 = true := by decide +kernel

private theorem right29TargetPart2At1088 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1088 64 = true := by decide +kernel

private theorem right29TargetPart2At1152 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1152 64 = true := by decide +kernel

private theorem right29TargetPart2At1216 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1216 64 = true := by decide +kernel

private theorem right29TargetPart2At1280 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1280 64 = true := by decide +kernel

private theorem right29TargetPart2At1344 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1344 64 = true := by decide +kernel

private theorem right29TargetPart2At1408 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1408 64 = true := by decide +kernel

private theorem right29TargetPart2At1472 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1472 64 = true := by decide +kernel

private theorem right29TargetPart2At1024Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1024 128 = true :=
  @audit_join _ 1024 64 64 right29TargetPart2At1024 right29TargetPart2At1088

private theorem right29TargetPart2At1152Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1152 128 = true :=
  @audit_join _ 1152 64 64 right29TargetPart2At1152 right29TargetPart2At1216

private theorem right29TargetPart2At1280Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1280 128 = true :=
  @audit_join _ 1280 64 64 right29TargetPart2At1280 right29TargetPart2At1344

private theorem right29TargetPart2At1408Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1408 128 = true :=
  @audit_join _ 1408 64 64 right29TargetPart2At1408 right29TargetPart2At1472

private theorem right29TargetPart2At1024Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1024 256 = true :=
  @audit_join _ 1024 128 128 right29TargetPart2At1024Count128 right29TargetPart2At1152Count128

private theorem right29TargetPart2At1280Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1280 256 = true :=
  @audit_join _ 1280 128 128 right29TargetPart2At1280Count128 right29TargetPart2At1408Count128

theorem right29TargetPart2 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 right29TargetPart2At1024Count256 right29TargetPart2At1280Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right29TargetPart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29TargetPart3At1536 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1536 64 = true := by decide +kernel

private theorem right29TargetPart3At1600 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1600 64 = true := by decide +kernel

private theorem right29TargetPart3At1664 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1664 64 = true := by decide +kernel

private theorem right29TargetPart3At1728 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1728 64 = true := by decide +kernel

private theorem right29TargetPart3At1792 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1792 64 = true := by decide +kernel

private theorem right29TargetPart3At1856 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1856 64 = true := by decide +kernel

private theorem right29TargetPart3At1920 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1920 64 = true := by decide +kernel

private theorem right29TargetPart3At1984 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1984 64 = true := by decide +kernel

private theorem right29TargetPart3At1536Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1536 128 = true :=
  @audit_join _ 1536 64 64 right29TargetPart3At1536 right29TargetPart3At1600

private theorem right29TargetPart3At1664Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1664 128 = true :=
  @audit_join _ 1664 64 64 right29TargetPart3At1664 right29TargetPart3At1728

private theorem right29TargetPart3At1792Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1792 128 = true :=
  @audit_join _ 1792 64 64 right29TargetPart3At1792 right29TargetPart3At1856

private theorem right29TargetPart3At1920Count128 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1920 128 = true :=
  @audit_join _ 1920 64 64 right29TargetPart3At1920 right29TargetPart3At1984

private theorem right29TargetPart3At1536Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1536 256 = true :=
  @audit_join _ 1536 128 128 right29TargetPart3At1536Count128 right29TargetPart3At1664Count128

private theorem right29TargetPart3At1792Count256 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1792 256 = true :=
  @audit_join _ 1792 128 128 right29TargetPart3At1792Count128 right29TargetPart3At1920Count128

theorem right29TargetPart3 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 right29TargetPart3At1536Count256 right29TargetPart3At1792Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
