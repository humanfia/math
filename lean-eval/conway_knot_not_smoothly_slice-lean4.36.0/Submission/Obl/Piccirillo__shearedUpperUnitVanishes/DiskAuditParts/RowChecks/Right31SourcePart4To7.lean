-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right31SourcePart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31SourcePart4At2048 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 2048 256 = true := by decide +kernel

private theorem right31SourcePart4At2304 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 2304 256 = true := by decide +kernel

theorem right31SourcePart4 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 right31SourcePart4At2048 right31SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31SourcePart5At2560 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 2560 256 = true := by decide +kernel

private theorem right31SourcePart5At2816 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 2816 256 = true := by decide +kernel

theorem right31SourcePart5 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 right31SourcePart5At2560 right31SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31SourcePart6At3072 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 3072 256 = true := by decide +kernel

private theorem right31SourcePart6At3328 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 3328 256 = true := by decide +kernel

theorem right31SourcePart6 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 3072 512 = true :=
  @audit_join _ 3072 256 256 right31SourcePart6At3072 right31SourcePart6At3328

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31SourcePart7At3584 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 3584 256 = true := by decide +kernel

private theorem right31SourcePart7At3840 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 3840 256 = true := by decide +kernel

theorem right31SourcePart7 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 3584 512 = true :=
  @audit_join _ 3584 256 256 right31SourcePart7At3584 right31SourcePart7At3840

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
