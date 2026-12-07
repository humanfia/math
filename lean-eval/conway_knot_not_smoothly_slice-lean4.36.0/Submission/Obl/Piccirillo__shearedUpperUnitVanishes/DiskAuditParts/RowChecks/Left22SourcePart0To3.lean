-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left22SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left21

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left22SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left22SourcePart0At0 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 0 256 = true := by decide +kernel

private theorem left22SourcePart0At256 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 256 256 = true := by decide +kernel

theorem left22SourcePart0 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left22SourcePart0At0 left22SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left22SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left22SourcePart1At512 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 512 256 = true := by decide +kernel

private theorem left22SourcePart1At768 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 768 256 = true := by decide +kernel

theorem left22SourcePart1 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left22SourcePart1At512 left22SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left22SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left22SourcePart2At1024 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 1024 256 = true := by decide +kernel

private theorem left22SourcePart2At1280 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 1280 256 = true := by decide +kernel

theorem left22SourcePart2 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 left22SourcePart2At1024 left22SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left22SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left22SourcePart3 : audit (checkOld (left22Cache.ops left22Crossing left22Layout) left21Reduced left22Expanded left22Chart) 1536 140 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
