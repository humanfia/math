-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left17TargetPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left17TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left17TargetPart0At0 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 0 64 = true := by decide +kernel

private theorem left17TargetPart0At64 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 64 64 = true := by decide +kernel

private theorem left17TargetPart0At128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 128 64 = true := by decide +kernel

private theorem left17TargetPart0At192 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 192 64 = true := by decide +kernel

private theorem left17TargetPart0At256 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 256 64 = true := by decide +kernel

private theorem left17TargetPart0At320 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 320 64 = true := by decide +kernel

private theorem left17TargetPart0At384 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 384 64 = true := by decide +kernel

private theorem left17TargetPart0At448 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 448 64 = true := by decide +kernel

private theorem left17TargetPart0At0Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left17TargetPart0At0 left17TargetPart0At64

private theorem left17TargetPart0At128Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 128 128 = true :=
  @audit_join _ 128 64 64 left17TargetPart0At128 left17TargetPart0At192

private theorem left17TargetPart0At256Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 256 128 = true :=
  @audit_join _ 256 64 64 left17TargetPart0At256 left17TargetPart0At320

private theorem left17TargetPart0At384Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 384 128 = true :=
  @audit_join _ 384 64 64 left17TargetPart0At384 left17TargetPart0At448

private theorem left17TargetPart0At0Count256 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 0 256 = true :=
  @audit_join _ 0 128 128 left17TargetPart0At0Count128 left17TargetPart0At128Count128

private theorem left17TargetPart0At256Count256 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 256 256 = true :=
  @audit_join _ 256 128 128 left17TargetPart0At256Count128 left17TargetPart0At384Count128

theorem left17TargetPart0 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left17TargetPart0At0Count256 left17TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left17TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left17TargetPart1At512 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 512 64 = true := by decide +kernel

private theorem left17TargetPart1At576 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 576 64 = true := by decide +kernel

private theorem left17TargetPart1At640 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 640 64 = true := by decide +kernel

private theorem left17TargetPart1At704 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 704 64 = true := by decide +kernel

private theorem left17TargetPart1At768 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 768 64 = true := by decide +kernel

private theorem left17TargetPart1At832 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 832 64 = true := by decide +kernel

private theorem left17TargetPart1At896 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 896 64 = true := by decide +kernel

private theorem left17TargetPart1At960 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 960 52 = true := by decide +kernel

private theorem left17TargetPart1At512Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 512 128 = true :=
  @audit_join _ 512 64 64 left17TargetPart1At512 left17TargetPart1At576

private theorem left17TargetPart1At640Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 640 128 = true :=
  @audit_join _ 640 64 64 left17TargetPart1At640 left17TargetPart1At704

private theorem left17TargetPart1At768Count128 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 768 128 = true :=
  @audit_join _ 768 64 64 left17TargetPart1At768 left17TargetPart1At832

private theorem left17TargetPart1At896Count116 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 896 116 = true :=
  @audit_join _ 896 64 52 left17TargetPart1At896 left17TargetPart1At960

private theorem left17TargetPart1At512Count256 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 512 256 = true :=
  @audit_join _ 512 128 128 left17TargetPart1At512Count128 left17TargetPart1At640Count128

private theorem left17TargetPart1At768Count244 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 768 244 = true :=
  @audit_join _ 768 128 116 left17TargetPart1At768Count128 left17TargetPart1At896Count116

theorem left17TargetPart1 : audit (CheckedRows.check left17Cache (left17Cache.ops left17Crossing left17Layout) left17Crossing left16Reduced left17Expanded left17Chart) 512 500 = true :=
  @audit_join _ 512 256 244 left17TargetPart1At512Count256 left17TargetPart1At768Count244

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
