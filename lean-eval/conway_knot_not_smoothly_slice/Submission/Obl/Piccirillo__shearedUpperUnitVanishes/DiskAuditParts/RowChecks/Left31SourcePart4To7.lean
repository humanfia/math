-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left31SourcePart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart4At2048 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 2048 256 = true := by decide +kernel

private theorem left31SourcePart4At2304 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 2304 256 = true := by decide +kernel

theorem left31SourcePart4 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 left31SourcePart4At2048 left31SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart5At2560 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 2560 256 = true := by decide +kernel

private theorem left31SourcePart5At2816 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 2816 256 = true := by decide +kernel

theorem left31SourcePart5 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 left31SourcePart5At2560 left31SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart6At3072 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 3072 256 = true := by decide +kernel

private theorem left31SourcePart6At3328 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 3328 256 = true := by decide +kernel

theorem left31SourcePart6 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 3072 512 = true :=
  @audit_join _ 3072 256 256 left31SourcePart6At3072 left31SourcePart6At3328

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart7At3584 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 3584 256 = true := by decide +kernel

private theorem left31SourcePart7At3840 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 3840 256 = true := by decide +kernel

theorem left31SourcePart7 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 3584 512 = true :=
  @audit_join _ 3584 256 256 left31SourcePart7At3584 left31SourcePart7At3840

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
