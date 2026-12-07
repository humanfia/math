-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left31SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart0At0 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 0 256 = true := by decide +kernel

private theorem left31SourcePart0At256 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 256 256 = true := by decide +kernel

theorem left31SourcePart0 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left31SourcePart0At0 left31SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart1At512 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 512 256 = true := by decide +kernel

private theorem left31SourcePart1At768 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 768 256 = true := by decide +kernel

theorem left31SourcePart1 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left31SourcePart1At512 left31SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart2At1024 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 1024 256 = true := by decide +kernel

private theorem left31SourcePart2At1280 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 1280 256 = true := by decide +kernel

theorem left31SourcePart2 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 left31SourcePart2At1024 left31SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart3At1536 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 1536 256 = true := by decide +kernel

private theorem left31SourcePart3At1792 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 1792 256 = true := by decide +kernel

theorem left31SourcePart3 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 left31SourcePart3At1536 left31SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
