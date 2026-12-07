-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left24SourcePart0To3.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left23

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left24SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left24SourcePart0At0 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 0 256 = true := by decide +kernel

private theorem left24SourcePart0At256 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 256 256 = true := by decide +kernel

theorem left24SourcePart0 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left24SourcePart0At0 left24SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left24SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left24SourcePart1At512 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 512 256 = true := by decide +kernel

private theorem left24SourcePart1At768 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 768 256 = true := by decide +kernel

theorem left24SourcePart1 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left24SourcePart1At512 left24SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left24SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left24SourcePart2At1024 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 1024 256 = true := by decide +kernel

private theorem left24SourcePart2At1280 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 1280 256 = true := by decide +kernel

theorem left24SourcePart2 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 1024 512 = true :=
  @audit_join _ 1024 256 256 left24SourcePart2At1024 left24SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left24SourcePart3.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left24SourcePart3At1536 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 1536 256 = true := by decide +kernel

private theorem left24SourcePart3At1792 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 1792 256 = true := by decide +kernel

theorem left24SourcePart3 : audit (checkOld (left24Cache.ops left24Crossing left24Layout) left23Reduced left24Expanded left24Chart) 1536 512 = true :=
  @audit_join _ 1536 256 256 left24SourcePart3At1536 left24SourcePart3At1792

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
