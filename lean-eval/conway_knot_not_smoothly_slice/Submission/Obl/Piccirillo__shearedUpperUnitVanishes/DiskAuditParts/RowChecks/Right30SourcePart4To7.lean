-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right30SourcePart4To7.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart4At2048 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 2048 256 = true := by decide +kernel

private theorem right30SourcePart4At2304 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 2304 256 = true := by decide +kernel

theorem right30SourcePart4 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 2048 512 = true :=
  @audit_join _ 2048 256 256 right30SourcePart4At2048 right30SourcePart4At2304

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart5.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart5At2560 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 2560 256 = true := by decide +kernel

private theorem right30SourcePart5At2816 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 2816 256 = true := by decide +kernel

theorem right30SourcePart5 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 2560 512 = true :=
  @audit_join _ 2560 256 256 right30SourcePart5At2560 right30SourcePart5At2816

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart6.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart6At3072 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 3072 256 = true := by decide +kernel

private theorem right30SourcePart6At3328 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 3328 256 = true := by decide +kernel

theorem right30SourcePart6 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 3072 512 = true :=
  @audit_join _ 3072 256 256 right30SourcePart6At3072 right30SourcePart6At3328

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart7.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right30SourcePart7At3584 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 3584 256 = true := by decide +kernel

private theorem right30SourcePart7At3840 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 3840 256 = true := by decide +kernel

theorem right30SourcePart7 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 3584 512 = true :=
  @audit_join _ 3584 256 256 right30SourcePart7At3584 right30SourcePart7At3840

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
