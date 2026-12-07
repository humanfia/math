-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left15TargetPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left15TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left15TargetPart0At0 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 0 64 = true := by decide +kernel

private theorem left15TargetPart0At64 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 64 64 = true := by decide +kernel

private theorem left15TargetPart0At128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 128 64 = true := by decide +kernel

private theorem left15TargetPart0At192 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 192 64 = true := by decide +kernel

private theorem left15TargetPart0At256 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 256 64 = true := by decide +kernel

private theorem left15TargetPart0At320 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 320 64 = true := by decide +kernel

private theorem left15TargetPart0At384 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 384 64 = true := by decide +kernel

private theorem left15TargetPart0At448 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 448 64 = true := by decide +kernel

private theorem left15TargetPart0At0Count128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left15TargetPart0At0 left15TargetPart0At64

private theorem left15TargetPart0At128Count128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 128 128 = true :=
  @audit_join _ 128 64 64 left15TargetPart0At128 left15TargetPart0At192

private theorem left15TargetPart0At256Count128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 256 128 = true :=
  @audit_join _ 256 64 64 left15TargetPart0At256 left15TargetPart0At320

private theorem left15TargetPart0At384Count128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 384 128 = true :=
  @audit_join _ 384 64 64 left15TargetPart0At384 left15TargetPart0At448

private theorem left15TargetPart0At0Count256 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 0 256 = true :=
  @audit_join _ 0 128 128 left15TargetPart0At0Count128 left15TargetPart0At128Count128

private theorem left15TargetPart0At256Count256 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 256 256 = true :=
  @audit_join _ 256 128 128 left15TargetPart0At256Count128 left15TargetPart0At384Count128

theorem left15TargetPart0 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left15TargetPart0At0Count256 left15TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left15TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left15TargetPart1At512 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 512 64 = true := by decide +kernel

private theorem left15TargetPart1At576 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 576 64 = true := by decide +kernel

private theorem left15TargetPart1At640 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 640 64 = true := by decide +kernel

private theorem left15TargetPart1At704 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 704 64 = true := by decide +kernel

private theorem left15TargetPart1At768 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 768 32 = true := by decide +kernel

private theorem left15TargetPart1At512Count128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 512 128 = true :=
  @audit_join _ 512 64 64 left15TargetPart1At512 left15TargetPart1At576

private theorem left15TargetPart1At640Count128 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 640 128 = true :=
  @audit_join _ 640 64 64 left15TargetPart1At640 left15TargetPart1At704

private theorem left15TargetPart1At512Count256 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 512 256 = true :=
  @audit_join _ 512 128 128 left15TargetPart1At512Count128 left15TargetPart1At640Count128

theorem left15TargetPart1 : audit (CheckedRows.check left15Cache (left15Cache.ops left15Crossing left15Layout) left15Crossing left14Reduced left15Expanded left15Chart) 512 288 = true :=
  @audit_join _ 512 256 32 left15TargetPart1At512Count256 left15TargetPart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
