-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left14TargetPart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left14
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left13

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left14TargetPart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left14TargetPart0At0 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 0 64 = true := by decide +kernel

private theorem left14TargetPart0At64 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 64 64 = true := by decide +kernel

private theorem left14TargetPart0At128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 128 64 = true := by decide +kernel

private theorem left14TargetPart0At192 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 192 64 = true := by decide +kernel

private theorem left14TargetPart0At256 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 256 64 = true := by decide +kernel

private theorem left14TargetPart0At320 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 320 64 = true := by decide +kernel

private theorem left14TargetPart0At384 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 384 64 = true := by decide +kernel

private theorem left14TargetPart0At448 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 448 64 = true := by decide +kernel

private theorem left14TargetPart0At0Count128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 0 128 = true :=
  @audit_join _ 0 64 64 left14TargetPart0At0 left14TargetPart0At64

private theorem left14TargetPart0At128Count128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 128 128 = true :=
  @audit_join _ 128 64 64 left14TargetPart0At128 left14TargetPart0At192

private theorem left14TargetPart0At256Count128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 256 128 = true :=
  @audit_join _ 256 64 64 left14TargetPart0At256 left14TargetPart0At320

private theorem left14TargetPart0At384Count128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 384 128 = true :=
  @audit_join _ 384 64 64 left14TargetPart0At384 left14TargetPart0At448

private theorem left14TargetPart0At0Count256 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 0 256 = true :=
  @audit_join _ 0 128 128 left14TargetPart0At0Count128 left14TargetPart0At128Count128

private theorem left14TargetPart0At256Count256 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 256 256 = true :=
  @audit_join _ 256 128 128 left14TargetPart0At256Count128 left14TargetPart0At384Count128

theorem left14TargetPart0 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left14TargetPart0At0Count256 left14TargetPart0At256Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left14TargetPart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left14TargetPart1At512 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 512 64 = true := by decide +kernel

private theorem left14TargetPart1At576 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 576 64 = true := by decide +kernel

private theorem left14TargetPart1At640 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 640 64 = true := by decide +kernel

private theorem left14TargetPart1At704 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 704 64 = true := by decide +kernel

private theorem left14TargetPart1At768 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 768 36 = true := by decide +kernel

private theorem left14TargetPart1At512Count128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 512 128 = true :=
  @audit_join _ 512 64 64 left14TargetPart1At512 left14TargetPart1At576

private theorem left14TargetPart1At640Count128 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 640 128 = true :=
  @audit_join _ 640 64 64 left14TargetPart1At640 left14TargetPart1At704

private theorem left14TargetPart1At512Count256 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 512 256 = true :=
  @audit_join _ 512 128 128 left14TargetPart1At512Count128 left14TargetPart1At640Count128

theorem left14TargetPart1 : audit (CheckedRows.check left14Cache (left14Cache.ops left14Crossing left14Layout) left14Crossing left13Reduced left14Expanded left14Chart) 512 292 = true :=
  @audit_join _ 512 256 36 left14TargetPart1At512Count256 left14TargetPart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
