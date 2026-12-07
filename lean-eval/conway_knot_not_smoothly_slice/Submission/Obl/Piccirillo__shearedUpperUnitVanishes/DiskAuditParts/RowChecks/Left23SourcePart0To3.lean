-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left23SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left22

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left23SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23SourcePart0At0 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 0 256 = true := by decide +kernel

private theorem left23SourcePart0At256 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 256 256 = true := by decide +kernel

theorem left23SourcePart0 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left23SourcePart0At0 left23SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left23SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23SourcePart1At512 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 512 256 = true := by decide +kernel

private theorem left23SourcePart1At768 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 768 256 = true := by decide +kernel

theorem left23SourcePart1 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left23SourcePart1At512 left23SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left23SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23SourcePart2At1024 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 1024 256 = true := by decide +kernel

private theorem left23SourcePart2At1280 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 1280 256 = true := by decide +kernel

theorem left23SourcePart2 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 left23SourcePart2At1024 left23SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left23SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left23SourcePart3At1536 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 1536 256 = true := by decide +kernel

private theorem left23SourcePart3At1792 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 1792 256 = true := by decide +kernel

theorem left23SourcePart3 : audit (checkOld (left23Cache.ops left23Crossing left23Layout) left22Reduced left23Expanded left23Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 left23SourcePart3At1536 left23SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
