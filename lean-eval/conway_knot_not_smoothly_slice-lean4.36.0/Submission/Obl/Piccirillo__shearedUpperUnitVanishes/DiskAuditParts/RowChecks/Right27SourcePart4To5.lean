-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right27SourcePart4To5.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right27SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27SourcePart4At2048 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 2048 256 = true := by decide +kernel

private theorem right27SourcePart4At2304 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 2304 256 = true := by decide +kernel

theorem right27SourcePart4 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 right27SourcePart4At2048 right27SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right27SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right27SourcePart5 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 2560 38 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
