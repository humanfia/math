-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right27SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right27
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right26

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right27SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27SourcePart0At0 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 0 256 = true := by decide +kernel

private theorem right27SourcePart0At256 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 256 256 = true := by decide +kernel

theorem right27SourcePart0 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right27SourcePart0At0 right27SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right27SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27SourcePart1At512 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 512 256 = true := by decide +kernel

private theorem right27SourcePart1At768 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 768 256 = true := by decide +kernel

theorem right27SourcePart1 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right27SourcePart1At512 right27SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right27SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27SourcePart2At1024 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 1024 256 = true := by decide +kernel

private theorem right27SourcePart2At1280 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 1280 256 = true := by decide +kernel

theorem right27SourcePart2 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 right27SourcePart2At1024 right27SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right27SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right27SourcePart3At1536 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 1536 256 = true := by decide +kernel

private theorem right27SourcePart3At1792 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 1792 256 = true := by decide +kernel

theorem right27SourcePart3 : audit (checkOld (right27Cache.ops right27Crossing right27Layout) right26Reduced right27Expanded right27Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 right27SourcePart3At1536 right27SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
