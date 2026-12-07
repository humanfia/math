-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left29SourcePart4To6.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left28

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left29SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left29SourcePart4At2048 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 2048 256 = true := by decide +kernel

private theorem left29SourcePart4At2304 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 2304 256 = true := by decide +kernel

theorem left29SourcePart4 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left29SourcePart4At2048 left29SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left29SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left29SourcePart5At2560 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 2560 256 = true := by decide +kernel

private theorem left29SourcePart5At2816 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 2816 256 = true := by decide +kernel

theorem left29SourcePart5 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 left29SourcePart5At2560 left29SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left29SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left29SourcePart6 : audit (checkOld (left29Cache.ops left29Crossing left29Layout) left28Reduced left29Expanded left29Chart) 3072 112 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
