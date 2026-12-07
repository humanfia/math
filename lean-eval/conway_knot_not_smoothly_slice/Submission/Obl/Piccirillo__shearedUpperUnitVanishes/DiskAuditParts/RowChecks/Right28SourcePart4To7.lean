-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right28SourcePart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right28
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart4At2048 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 2048 256 = true := by decide +kernel

private theorem right28SourcePart4At2304 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 2304 256 = true := by decide +kernel

theorem right28SourcePart4 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 right28SourcePart4At2048 right28SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart5At2560 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 2560 256 = true := by decide +kernel

private theorem right28SourcePart5At2816 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 2816 256 = true := by decide +kernel

theorem right28SourcePart5 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 right28SourcePart5At2560 right28SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right28SourcePart6At3072 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 3072 256 = true := by decide +kernel

private theorem right28SourcePart6At3328 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 3328 256 = true := by decide +kernel

theorem right28SourcePart6 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 3072 512 = true :=
  @audit_join _ 3072 256 256 right28SourcePart6At3072 right28SourcePart6At3328

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right28SourcePart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right28SourcePart7 : audit (checkOld (right28Cache.ops right28Crossing right28Layout) right27Reduced right28Expanded right28Chart) 3584 9 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
