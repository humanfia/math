-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left19TargetPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left19
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left19TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left19TargetPart0At0 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 0 64 = true := by decide +kernel

private theorem left19TargetPart0At64 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 64 64 = true := by decide +kernel

private theorem left19TargetPart0At128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 128 64 = true := by decide +kernel

private theorem left19TargetPart0At192 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 192 64 = true := by decide +kernel

private theorem left19TargetPart0At256 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 256 64 = true := by decide +kernel

private theorem left19TargetPart0At320 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 320 64 = true := by decide +kernel

private theorem left19TargetPart0At384 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 384 64 = true := by decide +kernel

private theorem left19TargetPart0At448 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 448 64 = true := by decide +kernel

private theorem left19TargetPart0At0Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left19TargetPart0At0 left19TargetPart0At64

private theorem left19TargetPart0At128Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 128 128 = true :=
  @audit_join _ 128 64 64 left19TargetPart0At128 left19TargetPart0At192

private theorem left19TargetPart0At256Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 256 128 = true :=
  @audit_join _ 256 64 64 left19TargetPart0At256 left19TargetPart0At320

private theorem left19TargetPart0At384Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 384 128 = true :=
  @audit_join _ 384 64 64 left19TargetPart0At384 left19TargetPart0At448

private theorem left19TargetPart0At0Count256 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 0 256 = true :=
  @audit_join _ 0 128 128 left19TargetPart0At0Count128 left19TargetPart0At128Count128

private theorem left19TargetPart0At256Count256 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 256 256 = true :=
  @audit_join _ 256 128 128 left19TargetPart0At256Count128 left19TargetPart0At384Count128

theorem left19TargetPart0 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left19TargetPart0At0Count256 left19TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left19TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left19TargetPart1At512 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 512 64 = true := by decide +kernel

private theorem left19TargetPart1At576 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 576 64 = true := by decide +kernel

private theorem left19TargetPart1At640 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 640 64 = true := by decide +kernel

private theorem left19TargetPart1At704 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 704 64 = true := by decide +kernel

private theorem left19TargetPart1At768 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 768 64 = true := by decide +kernel

private theorem left19TargetPart1At832 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 832 64 = true := by decide +kernel

private theorem left19TargetPart1At896 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 896 64 = true := by decide +kernel

private theorem left19TargetPart1At960 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 960 64 = true := by decide +kernel

private theorem left19TargetPart1At512Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 512 128 = true :=
  @audit_join _ 512 64 64 left19TargetPart1At512 left19TargetPart1At576

private theorem left19TargetPart1At640Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 640 128 = true :=
  @audit_join _ 640 64 64 left19TargetPart1At640 left19TargetPart1At704

private theorem left19TargetPart1At768Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 768 128 = true :=
  @audit_join _ 768 64 64 left19TargetPart1At768 left19TargetPart1At832

private theorem left19TargetPart1At896Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 896 128 = true :=
  @audit_join _ 896 64 64 left19TargetPart1At896 left19TargetPart1At960

private theorem left19TargetPart1At512Count256 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 512 256 = true :=
  @audit_join _ 512 128 128 left19TargetPart1At512Count128 left19TargetPart1At640Count128

private theorem left19TargetPart1At768Count256 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 768 256 = true :=
  @audit_join _ 768 128 128 left19TargetPart1At768Count128 left19TargetPart1At896Count128

theorem left19TargetPart1 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left19TargetPart1At512Count256 left19TargetPart1At768Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left19TargetPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left19TargetPart2At1024 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1024 64 = true := by decide +kernel

private theorem left19TargetPart2At1088 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1088 64 = true := by decide +kernel

private theorem left19TargetPart2At1152 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1152 64 = true := by decide +kernel

private theorem left19TargetPart2At1216 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1216 64 = true := by decide +kernel

private theorem left19TargetPart2At1280 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1280 32 = true := by decide +kernel

private theorem left19TargetPart2At1024Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1024 128 = true :=
  @audit_join _ 1024 64 64 left19TargetPart2At1024 left19TargetPart2At1088

private theorem left19TargetPart2At1152Count128 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1152 128 = true :=
  @audit_join _ 1152 64 64 left19TargetPart2At1152 left19TargetPart2At1216

private theorem left19TargetPart2At1024Count256 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1024 256 = true :=
  @audit_join _ 1024 128 128 left19TargetPart2At1024Count128 left19TargetPart2At1152Count128

theorem left19TargetPart2 : audit (CheckedRows.check left19Cache (left19Cache.ops left19Crossing left19Layout) left19Crossing left18Reduced left19Expanded left19Chart) 1024 288 = true :=
  @audit_join _ 1024 256 32 left19TargetPart2At1024Count256 left19TargetPart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
