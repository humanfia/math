-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left26TargetPart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left26TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26TargetPart4At2048 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2048 64 = true := by decide +kernel

private theorem left26TargetPart4At2112 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2112 64 = true := by decide +kernel

private theorem left26TargetPart4At2176 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2176 64 = true := by decide +kernel

private theorem left26TargetPart4At2240 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2240 64 = true := by decide +kernel

private theorem left26TargetPart4At2304 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2304 64 = true := by decide +kernel

private theorem left26TargetPart4At2368 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2368 64 = true := by decide +kernel

private theorem left26TargetPart4At2432 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2432 64 = true := by decide +kernel

private theorem left26TargetPart4At2496 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2496 2 = true := by decide +kernel

private theorem left26TargetPart4At2048Count128 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2048 128 = true :=
  @audit_join _ 2048 64 64 left26TargetPart4At2048 left26TargetPart4At2112

private theorem left26TargetPart4At2176Count128 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2176 128 = true :=
  @audit_join _ 2176 64 64 left26TargetPart4At2176 left26TargetPart4At2240

private theorem left26TargetPart4At2304Count128 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2304 128 = true :=
  @audit_join _ 2304 64 64 left26TargetPart4At2304 left26TargetPart4At2368

private theorem left26TargetPart4At2432Count66 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2432 66 = true :=
  @audit_join _ 2432 64 2 left26TargetPart4At2432 left26TargetPart4At2496

private theorem left26TargetPart4At2048Count256 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2048 256 = true :=
  @audit_join _ 2048 128 128 left26TargetPart4At2048Count128 left26TargetPart4At2176Count128

private theorem left26TargetPart4At2304Count194 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2304 194 = true :=
  @audit_join _ 2304 128 66 left26TargetPart4At2304Count128 left26TargetPart4At2432Count66

theorem left26TargetPart4 : audit (CheckedRows.check left26Cache (left26Cache.ops left26Crossing left26Layout) left26Crossing left25Reduced left26Expanded left26Chart) 2048 450 = true :=
  @audit_join _ 2048 256 194 left26TargetPart4At2048Count256 left26TargetPart4At2304Count194

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
