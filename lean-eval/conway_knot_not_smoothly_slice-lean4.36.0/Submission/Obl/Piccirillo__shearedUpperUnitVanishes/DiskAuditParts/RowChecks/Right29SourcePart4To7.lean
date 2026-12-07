-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right29SourcePart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart4At2048 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 2048 256 = true := by decide +kernel

private theorem right29SourcePart4At2304 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 2304 256 = true := by decide +kernel

theorem right29SourcePart4 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 right29SourcePart4At2048 right29SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart5At2560 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 2560 256 = true := by decide +kernel

private theorem right29SourcePart5At2816 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 2816 256 = true := by decide +kernel

theorem right29SourcePart5 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 right29SourcePart5At2560 right29SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart6At3072 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 3072 256 = true := by decide +kernel

private theorem right29SourcePart6At3328 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 3328 256 = true := by decide +kernel

theorem right29SourcePart6 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 3072 512 = true :=
  @audit_join _ 3072 256 256 right29SourcePart6At3072 right29SourcePart6At3328

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right29SourcePart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right29SourcePart7At3584 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 3584 256 = true := by decide +kernel

private theorem right29SourcePart7At3840 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 3840 255 = true := by decide +kernel

theorem right29SourcePart7 : audit (checkOld (right29Cache.ops right29Crossing right29Layout) right28Reduced right29Expanded right29Chart) 3584 511 = true :=
  @audit_join _ 3584 256 255 right29SourcePart7At3584 right29SourcePart7At3840

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
