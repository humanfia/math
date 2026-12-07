-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left25SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left25SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left25SourcePart0At0 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 0 256 = true := by decide +kernel

private theorem left25SourcePart0At256 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 256 256 = true := by decide +kernel

theorem left25SourcePart0 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left25SourcePart0At0 left25SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left25SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left25SourcePart1At512 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 512 256 = true := by decide +kernel

private theorem left25SourcePart1At768 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 768 256 = true := by decide +kernel

theorem left25SourcePart1 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left25SourcePart1At512 left25SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left25SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left25SourcePart2At1024 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 1024 256 = true := by decide +kernel

private theorem left25SourcePart2At1280 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 1280 256 = true := by decide +kernel

theorem left25SourcePart2 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 left25SourcePart2At1024 left25SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left25SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left25SourcePart3At1536 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 1536 256 = true := by decide +kernel

private theorem left25SourcePart3At1792 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 1792 256 = true := by decide +kernel

theorem left25SourcePart3 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 left25SourcePart3At1536 left25SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
