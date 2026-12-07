-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right24TargetPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right24TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right24TargetPart0At0 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 0 64 = true := by decide +kernel

private theorem right24TargetPart0At64 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 64 64 = true := by decide +kernel

private theorem right24TargetPart0At128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 128 64 = true := by decide +kernel

private theorem right24TargetPart0At192 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 192 64 = true := by decide +kernel

private theorem right24TargetPart0At256 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 256 64 = true := by decide +kernel

private theorem right24TargetPart0At320 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 320 64 = true := by decide +kernel

private theorem right24TargetPart0At384 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 384 64 = true := by decide +kernel

private theorem right24TargetPart0At448 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 448 64 = true := by decide +kernel

private theorem right24TargetPart0At0Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right24TargetPart0At0 right24TargetPart0At64

private theorem right24TargetPart0At128Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right24TargetPart0At128 right24TargetPart0At192

private theorem right24TargetPart0At256Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 256 128 = true :=
  @audit_join _ 256 64 64 right24TargetPart0At256 right24TargetPart0At320

private theorem right24TargetPart0At384Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 384 128 = true :=
  @audit_join _ 384 64 64 right24TargetPart0At384 right24TargetPart0At448

private theorem right24TargetPart0At0Count256 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right24TargetPart0At0Count128 right24TargetPart0At128Count128

private theorem right24TargetPart0At256Count256 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 256 256 = true :=
  @audit_join _ 256 128 128 right24TargetPart0At256Count128 right24TargetPart0At384Count128

theorem right24TargetPart0 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right24TargetPart0At0Count256 right24TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right24TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right24TargetPart1At512 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 512 64 = true := by decide +kernel

private theorem right24TargetPart1At576 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 576 64 = true := by decide +kernel

private theorem right24TargetPart1At640 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 640 64 = true := by decide +kernel

private theorem right24TargetPart1At704 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 704 64 = true := by decide +kernel

private theorem right24TargetPart1At768 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 768 64 = true := by decide +kernel

private theorem right24TargetPart1At832 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 832 64 = true := by decide +kernel

private theorem right24TargetPart1At896 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 896 64 = true := by decide +kernel

private theorem right24TargetPart1At960 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 960 64 = true := by decide +kernel

private theorem right24TargetPart1At512Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 512 128 = true :=
  @audit_join _ 512 64 64 right24TargetPart1At512 right24TargetPart1At576

private theorem right24TargetPart1At640Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 640 128 = true :=
  @audit_join _ 640 64 64 right24TargetPart1At640 right24TargetPart1At704

private theorem right24TargetPart1At768Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 768 128 = true :=
  @audit_join _ 768 64 64 right24TargetPart1At768 right24TargetPart1At832

private theorem right24TargetPart1At896Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 896 128 = true :=
  @audit_join _ 896 64 64 right24TargetPart1At896 right24TargetPart1At960

private theorem right24TargetPart1At512Count256 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 512 256 = true :=
  @audit_join _ 512 128 128 right24TargetPart1At512Count128 right24TargetPart1At640Count128

private theorem right24TargetPart1At768Count256 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 768 256 = true :=
  @audit_join _ 768 128 128 right24TargetPart1At768Count128 right24TargetPart1At896Count128

theorem right24TargetPart1 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right24TargetPart1At512Count256 right24TargetPart1At768Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right24TargetPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right24TargetPart2At1024 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1024 64 = true := by decide +kernel

private theorem right24TargetPart2At1088 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1088 64 = true := by decide +kernel

private theorem right24TargetPart2At1152 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1152 64 = true := by decide +kernel

private theorem right24TargetPart2At1216 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1216 64 = true := by decide +kernel

private theorem right24TargetPart2At1280 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1280 64 = true := by decide +kernel

private theorem right24TargetPart2At1344 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1344 64 = true := by decide +kernel

private theorem right24TargetPart2At1408 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1408 64 = true := by decide +kernel

private theorem right24TargetPart2At1472 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1472 14 = true := by decide +kernel

private theorem right24TargetPart2At1024Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1024 128 = true :=
  @audit_join _ 1024 64 64 right24TargetPart2At1024 right24TargetPart2At1088

private theorem right24TargetPart2At1152Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1152 128 = true :=
  @audit_join _ 1152 64 64 right24TargetPart2At1152 right24TargetPart2At1216

private theorem right24TargetPart2At1280Count128 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1280 128 = true :=
  @audit_join _ 1280 64 64 right24TargetPart2At1280 right24TargetPart2At1344

private theorem right24TargetPart2At1408Count78 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1408 78 = true :=
  @audit_join _ 1408 64 14 right24TargetPart2At1408 right24TargetPart2At1472

private theorem right24TargetPart2At1024Count256 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1024 256 = true :=
  @audit_join _ 1024 128 128 right24TargetPart2At1024Count128 right24TargetPart2At1152Count128

private theorem right24TargetPart2At1280Count206 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1280 206 = true :=
  @audit_join _ 1280 128 78 right24TargetPart2At1280Count128 right24TargetPart2At1408Count78

theorem right24TargetPart2 : audit (CheckedRows.check right24Cache (right24Cache.ops right24Crossing right24Layout) right24Crossing right23Reduced right24Expanded right24Chart) 1024 462 = true :=
  @audit_join _ 1024 256 206 right24TargetPart2At1024Count256 right24TargetPart2At1280Count206

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
