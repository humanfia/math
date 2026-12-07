-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left25TargetPart4To5.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left25TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left25TargetPart4At2048 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2048 64 = true := by decide +kernel

private theorem left25TargetPart4At2112 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2112 64 = true := by decide +kernel

private theorem left25TargetPart4At2176 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2176 64 = true := by decide +kernel

private theorem left25TargetPart4At2240 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2240 64 = true := by decide +kernel

private theorem left25TargetPart4At2304 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2304 64 = true := by decide +kernel

private theorem left25TargetPart4At2368 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2368 64 = true := by decide +kernel

private theorem left25TargetPart4At2432 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2432 64 = true := by decide +kernel

private theorem left25TargetPart4At2496 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2496 64 = true := by decide +kernel

private theorem left25TargetPart4At2048Count128 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2048 128 = true :=
  @audit_join _ 2048 64 64 left25TargetPart4At2048 left25TargetPart4At2112

private theorem left25TargetPart4At2176Count128 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2176 128 = true :=
  @audit_join _ 2176 64 64 left25TargetPart4At2176 left25TargetPart4At2240

private theorem left25TargetPart4At2304Count128 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2304 128 = true :=
  @audit_join _ 2304 64 64 left25TargetPart4At2304 left25TargetPart4At2368

private theorem left25TargetPart4At2432Count128 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2432 128 = true :=
  @audit_join _ 2432 64 64 left25TargetPart4At2432 left25TargetPart4At2496

private theorem left25TargetPart4At2048Count256 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2048 256 = true :=
  @audit_join _ 2048 128 128 left25TargetPart4At2048Count128 left25TargetPart4At2176Count128

private theorem left25TargetPart4At2304Count256 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2304 256 = true :=
  @audit_join _ 2304 128 128 left25TargetPart4At2304Count128 left25TargetPart4At2432Count128

theorem left25TargetPart4 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left25TargetPart4At2048Count256 left25TargetPart4At2304Count256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left25TargetPart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left25TargetPart5 : audit (CheckedRows.check left25Cache (left25Cache.ops left25Crossing left25Layout) left25Crossing left24Reduced left25Expanded left25Chart) 2560 48 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
