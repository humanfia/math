-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left23TargetPart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left23TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23TargetPart4At2048 : audit (CheckedRows.check left23Cache (left23Cache.ops left23Crossing left23Layout) left23Crossing left22Reduced left23Expanded left23Chart) 2048 64 = true := by decide +kernel

private theorem left23TargetPart4At2112 : audit (CheckedRows.check left23Cache (left23Cache.ops left23Crossing left23Layout) left23Crossing left22Reduced left23Expanded left23Chart) 2112 14 = true := by decide +kernel

theorem left23TargetPart4 : audit (CheckedRows.check left23Cache (left23Cache.ops left23Crossing left23Layout) left23Crossing left22Reduced left23Expanded left23Chart) 2048 78 = true :=
  @audit_join _ 2048 64 14 left23TargetPart4At2048 left23TargetPart4At2112

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
