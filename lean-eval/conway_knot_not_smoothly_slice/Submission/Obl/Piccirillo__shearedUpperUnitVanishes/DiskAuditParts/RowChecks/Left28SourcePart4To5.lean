-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left28SourcePart4To5.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left28SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28SourcePart4At2048 : audit (checkOld (left28Cache.ops left28Crossing left28Layout) left27Reduced left28Expanded left28Chart) 2048 256 = true := by decide +kernel

private theorem left28SourcePart4At2304 : audit (checkOld (left28Cache.ops left28Crossing left28Layout) left27Reduced left28Expanded left28Chart) 2304 256 = true := by decide +kernel

theorem left28SourcePart4 : audit (checkOld (left28Cache.ops left28Crossing left28Layout) left27Reduced left28Expanded left28Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left28SourcePart4At2048 left28SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left28SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left28SourcePart5At2560 : audit (checkOld (left28Cache.ops left28Crossing left28Layout) left27Reduced left28Expanded left28Chart) 2560 256 = true := by decide +kernel

private theorem left28SourcePart5At2816 : audit (checkOld (left28Cache.ops left28Crossing left28Layout) left27Reduced left28Expanded left28Chart) 2816 240 = true := by decide +kernel

theorem left28SourcePart5 : audit (checkOld (left28Cache.ops left28Crossing left28Layout) left27Reduced left28Expanded left28Chart) 2560 496 = true :=
  @audit_join _ 2560 256 240 left28SourcePart5At2560 left28SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
