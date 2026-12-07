-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left30SourcePart4To6.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left30SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30SourcePart4At2048 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 2048 256 = true := by decide +kernel

private theorem left30SourcePart4At2304 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 2304 256 = true := by decide +kernel

theorem left30SourcePart4 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left30SourcePart4At2048 left30SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left30SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left30SourcePart5At2560 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 2560 256 = true := by decide +kernel

private theorem left30SourcePart5At2816 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 2816 256 = true := by decide +kernel

theorem left30SourcePart5 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 left30SourcePart5At2560 left30SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left30SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left30SourcePart6 : audit (checkOld (left30Cache.ops left30Crossing left30Layout) left29Reduced left30Expanded left30Chart) 3072 6 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
