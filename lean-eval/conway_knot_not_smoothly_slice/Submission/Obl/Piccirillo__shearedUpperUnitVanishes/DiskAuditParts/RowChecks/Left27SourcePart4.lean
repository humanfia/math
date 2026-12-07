-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left27SourcePart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left27SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left27SourcePart4At2048 : audit (checkOld (left27Cache.ops left27Crossing left27Layout) left26Reduced left27Expanded left27Chart) 2048 256 = true := by decide +kernel

private theorem left27SourcePart4At2304 : audit (checkOld (left27Cache.ops left27Crossing left27Layout) left26Reduced left27Expanded left27Chart) 2304 194 = true := by decide +kernel

theorem left27SourcePart4 : audit (checkOld (left27Cache.ops left27Crossing left27Layout) left26Reduced left27Expanded left27Chart) 2048 450 = true :=
  @audit_join _ 2048 256 194 left27SourcePart4At2048 left27SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
