-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left18TargetPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left18TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left18TargetPart0At0 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 0 64 = true := by decide +kernel

private theorem left18TargetPart0At64 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 64 64 = true := by decide +kernel

private theorem left18TargetPart0At128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 128 64 = true := by decide +kernel

private theorem left18TargetPart0At192 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 192 64 = true := by decide +kernel

private theorem left18TargetPart0At256 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 256 64 = true := by decide +kernel

private theorem left18TargetPart0At320 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 320 64 = true := by decide +kernel

private theorem left18TargetPart0At384 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 384 64 = true := by decide +kernel

private theorem left18TargetPart0At448 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 448 64 = true := by decide +kernel

private theorem left18TargetPart0At0Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left18TargetPart0At0 left18TargetPart0At64

private theorem left18TargetPart0At128Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 128 128 = true :=
  @audit_join _ 128 64 64 left18TargetPart0At128 left18TargetPart0At192

private theorem left18TargetPart0At256Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 256 128 = true :=
  @audit_join _ 256 64 64 left18TargetPart0At256 left18TargetPart0At320

private theorem left18TargetPart0At384Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 384 128 = true :=
  @audit_join _ 384 64 64 left18TargetPart0At384 left18TargetPart0At448

private theorem left18TargetPart0At0Count256 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 0 256 = true :=
  @audit_join _ 0 128 128 left18TargetPart0At0Count128 left18TargetPart0At128Count128

private theorem left18TargetPart0At256Count256 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 256 256 = true :=
  @audit_join _ 256 128 128 left18TargetPart0At256Count128 left18TargetPart0At384Count128

theorem left18TargetPart0 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left18TargetPart0At0Count256 left18TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left18TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left18TargetPart1At512 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 512 64 = true := by decide +kernel

private theorem left18TargetPart1At576 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 576 64 = true := by decide +kernel

private theorem left18TargetPart1At640 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 640 64 = true := by decide +kernel

private theorem left18TargetPart1At704 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 704 64 = true := by decide +kernel

private theorem left18TargetPart1At768 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 768 64 = true := by decide +kernel

private theorem left18TargetPart1At832 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 832 64 = true := by decide +kernel

private theorem left18TargetPart1At896 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 896 64 = true := by decide +kernel

private theorem left18TargetPart1At960 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 960 64 = true := by decide +kernel

private theorem left18TargetPart1At512Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 512 128 = true :=
  @audit_join _ 512 64 64 left18TargetPart1At512 left18TargetPart1At576

private theorem left18TargetPart1At640Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 640 128 = true :=
  @audit_join _ 640 64 64 left18TargetPart1At640 left18TargetPart1At704

private theorem left18TargetPart1At768Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 768 128 = true :=
  @audit_join _ 768 64 64 left18TargetPart1At768 left18TargetPart1At832

private theorem left18TargetPart1At896Count128 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 896 128 = true :=
  @audit_join _ 896 64 64 left18TargetPart1At896 left18TargetPart1At960

private theorem left18TargetPart1At512Count256 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 512 256 = true :=
  @audit_join _ 512 128 128 left18TargetPart1At512Count128 left18TargetPart1At640Count128

private theorem left18TargetPart1At768Count256 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 768 256 = true :=
  @audit_join _ 768 128 128 left18TargetPart1At768Count128 left18TargetPart1At896Count128

theorem left18TargetPart1 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left18TargetPart1At512Count256 left18TargetPart1At768Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left18TargetPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left18TargetPart2At1024 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 1024 64 = true := by decide +kernel

private theorem left18TargetPart2At1088 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 1088 18 = true := by decide +kernel

theorem left18TargetPart2 : audit (CheckedRows.check left18Cache (left18Cache.ops left18Crossing left18Layout) left18Crossing left17Reduced left18Expanded left18Chart) 1024 82 = true :=
  @audit_join _ 1024 64 18 left18TargetPart2At1024 left18TargetPart2At1088

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
