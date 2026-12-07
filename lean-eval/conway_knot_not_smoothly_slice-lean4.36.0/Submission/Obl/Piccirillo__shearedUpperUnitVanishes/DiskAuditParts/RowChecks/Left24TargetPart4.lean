-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left24TargetPart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left24TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left24TargetPart4At2048 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2048 64 = true := by decide +kernel

private theorem left24TargetPart4At2112 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2112 64 = true := by decide +kernel

private theorem left24TargetPart4At2176 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2176 64 = true := by decide +kernel

private theorem left24TargetPart4At2240 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2240 14 = true := by decide +kernel

private theorem left24TargetPart4At2048Count128 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2048 128 = true :=
  @audit_join _ 2048 64 64 left24TargetPart4At2048 left24TargetPart4At2112

private theorem left24TargetPart4At2176Count78 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2176 78 = true :=
  @audit_join _ 2176 64 14 left24TargetPart4At2176 left24TargetPart4At2240

theorem left24TargetPart4 : audit (CheckedRows.check left24Cache (left24Cache.ops left24Crossing left24Layout) left24Crossing left23Reduced left24Expanded left24Chart) 2048 206 = true :=
  @audit_join _ 2048 128 78 left24TargetPart4At2048Count128 left24TargetPart4At2176Count78

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
