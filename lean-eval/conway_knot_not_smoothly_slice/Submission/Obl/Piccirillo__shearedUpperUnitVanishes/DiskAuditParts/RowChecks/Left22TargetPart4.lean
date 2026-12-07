-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left22TargetPart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Left22TargetPart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left22TargetPart4At2048 : audit (CheckedRows.check left22Cache (left22Cache.ops left22Crossing left22Layout) left22Crossing left21Reduced left22Expanded left22Chart) 2048 64 = true := by decide +kernel

private theorem left22TargetPart4At2112 : audit (CheckedRows.check left22Cache (left22Cache.ops left22Crossing left22Layout) left22Crossing left21Reduced left22Expanded left22Chart) 2112 62 = true := by decide +kernel

theorem left22TargetPart4 : audit (CheckedRows.check left22Cache (left22Cache.ops left22Crossing left22Layout) left22Crossing left21Reduced left22Expanded left22Chart) 2048 126 = true :=
  @audit_join _ 2048 64 62 left22TargetPart4At2048 left22TargetPart4At2112

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
