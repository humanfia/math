-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left26SourcePart4To5.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left26
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left26SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left26SourcePart4At2048 : audit (checkOld (left26Cache.ops left26Crossing left26Layout) left25Reduced left26Expanded left26Chart) 2048 256 = true := by decide +kernel

private theorem left26SourcePart4At2304 : audit (checkOld (left26Cache.ops left26Crossing left26Layout) left25Reduced left26Expanded left26Chart) 2304 256 = true := by decide +kernel

theorem left26SourcePart4 : audit (checkOld (left26Cache.ops left26Crossing left26Layout) left25Reduced left26Expanded left26Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left26SourcePart4At2048 left26SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left26SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left26SourcePart5 : audit (checkOld (left26Cache.ops left26Crossing left26Layout) left25Reduced left26Expanded left26Chart) 2560 48 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
