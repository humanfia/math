-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right22TargetPart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right22TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22TargetPart0At0 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 0 64 = true := by decide +kernel

private theorem right22TargetPart0At64 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 64 64 = true := by decide +kernel

private theorem right22TargetPart0At128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 128 64 = true := by decide +kernel

private theorem right22TargetPart0At192 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 192 64 = true := by decide +kernel

private theorem right22TargetPart0At256 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 256 64 = true := by decide +kernel

private theorem right22TargetPart0At320 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 320 64 = true := by decide +kernel

private theorem right22TargetPart0At384 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 384 64 = true := by decide +kernel

private theorem right22TargetPart0At448 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 448 64 = true := by decide +kernel

private theorem right22TargetPart0At0Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right22TargetPart0At0 right22TargetPart0At64

private theorem right22TargetPart0At128Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right22TargetPart0At128 right22TargetPart0At192

private theorem right22TargetPart0At256Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 256 128 = true :=
  @audit_join _ 256 64 64 right22TargetPart0At256 right22TargetPart0At320

private theorem right22TargetPart0At384Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 384 128 = true :=
  @audit_join _ 384 64 64 right22TargetPart0At384 right22TargetPart0At448

private theorem right22TargetPart0At0Count256 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right22TargetPart0At0Count128 right22TargetPart0At128Count128

private theorem right22TargetPart0At256Count256 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 256 256 = true :=
  @audit_join _ 256 128 128 right22TargetPart0At256Count128 right22TargetPart0At384Count128

theorem right22TargetPart0 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right22TargetPart0At0Count256 right22TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right22TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22TargetPart1At512 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 512 64 = true := by decide +kernel

private theorem right22TargetPart1At576 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 576 64 = true := by decide +kernel

private theorem right22TargetPart1At640 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 640 64 = true := by decide +kernel

private theorem right22TargetPart1At704 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 704 64 = true := by decide +kernel

private theorem right22TargetPart1At768 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 768 64 = true := by decide +kernel

private theorem right22TargetPart1At832 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 832 64 = true := by decide +kernel

private theorem right22TargetPart1At896 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 896 64 = true := by decide +kernel

private theorem right22TargetPart1At960 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 960 64 = true := by decide +kernel

private theorem right22TargetPart1At512Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 512 128 = true :=
  @audit_join _ 512 64 64 right22TargetPart1At512 right22TargetPart1At576

private theorem right22TargetPart1At640Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 640 128 = true :=
  @audit_join _ 640 64 64 right22TargetPart1At640 right22TargetPart1At704

private theorem right22TargetPart1At768Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 768 128 = true :=
  @audit_join _ 768 64 64 right22TargetPart1At768 right22TargetPart1At832

private theorem right22TargetPart1At896Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 896 128 = true :=
  @audit_join _ 896 64 64 right22TargetPart1At896 right22TargetPart1At960

private theorem right22TargetPart1At512Count256 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 512 256 = true :=
  @audit_join _ 512 128 128 right22TargetPart1At512Count128 right22TargetPart1At640Count128

private theorem right22TargetPart1At768Count256 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 768 256 = true :=
  @audit_join _ 768 128 128 right22TargetPart1At768Count128 right22TargetPart1At896Count128

theorem right22TargetPart1 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right22TargetPart1At512Count256 right22TargetPart1At768Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right22TargetPart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22TargetPart2At1024 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 1024 64 = true := by decide +kernel

private theorem right22TargetPart2At1088 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 1088 64 = true := by decide +kernel

private theorem right22TargetPart2At1152 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 1152 32 = true := by decide +kernel

private theorem right22TargetPart2At1024Count128 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 1024 128 = true :=
  @audit_join _ 1024 64 64 right22TargetPart2At1024 right22TargetPart2At1088

theorem right22TargetPart2 : audit (CheckedRows.check right22Cache (right22Cache.ops right22Crossing right22Layout) right22Crossing right21Reduced right22Expanded right22Chart) 1024 160 = true :=
  @audit_join _ 1024 128 32 right22TargetPart2At1024Count128 right22TargetPart2At1152

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
