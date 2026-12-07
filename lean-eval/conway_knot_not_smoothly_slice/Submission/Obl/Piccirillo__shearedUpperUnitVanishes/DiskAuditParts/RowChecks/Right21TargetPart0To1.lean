-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right21TargetPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right21
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right20

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right21TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right21TargetPart0At0 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 0 64 = true := by decide +kernel

private theorem right21TargetPart0At64 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 64 64 = true := by decide +kernel

private theorem right21TargetPart0At128 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 128 64 = true := by decide +kernel

private theorem right21TargetPart0At192 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 192 64 = true := by decide +kernel

private theorem right21TargetPart0At256 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 256 64 = true := by decide +kernel

private theorem right21TargetPart0At320 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 320 64 = true := by decide +kernel

private theorem right21TargetPart0At384 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 384 64 = true := by decide +kernel

private theorem right21TargetPart0At448 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 448 64 = true := by decide +kernel

private theorem right21TargetPart0At0Count128 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 0 128 = true :=
  @audit_join _ 0 64 64 right21TargetPart0At0 right21TargetPart0At64

private theorem right21TargetPart0At128Count128 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 128 128 = true :=
  @audit_join _ 128 64 64 right21TargetPart0At128 right21TargetPart0At192

private theorem right21TargetPart0At256Count128 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 256 128 = true :=
  @audit_join _ 256 64 64 right21TargetPart0At256 right21TargetPart0At320

private theorem right21TargetPart0At384Count128 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 384 128 = true :=
  @audit_join _ 384 64 64 right21TargetPart0At384 right21TargetPart0At448

private theorem right21TargetPart0At0Count256 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 0 256 = true :=
  @audit_join _ 0 128 128 right21TargetPart0At0Count128 right21TargetPart0At128Count128

private theorem right21TargetPart0At256Count256 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 256 256 = true :=
  @audit_join _ 256 128 128 right21TargetPart0At256Count128 right21TargetPart0At384Count128

theorem right21TargetPart0 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right21TargetPart0At0Count256 right21TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right21TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right21TargetPart1At512 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 512 64 = true := by decide +kernel

private theorem right21TargetPart1At576 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 576 64 = true := by decide +kernel

private theorem right21TargetPart1At640 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 640 64 = true := by decide +kernel

private theorem right21TargetPart1At704 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 704 62 = true := by decide +kernel

private theorem right21TargetPart1At512Count128 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 512 128 = true :=
  @audit_join _ 512 64 64 right21TargetPart1At512 right21TargetPart1At576

private theorem right21TargetPart1At640Count126 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 640 126 = true :=
  @audit_join _ 640 64 62 right21TargetPart1At640 right21TargetPart1At704

theorem right21TargetPart1 : audit (CheckedRows.check right21Cache (right21Cache.ops right21Crossing right21Layout) right21Crossing right20Reduced right21Expanded right21Chart) 512 254 = true :=
  @audit_join _ 512 128 126 right21TargetPart1At512Count128 right21TargetPart1At640Count126

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
