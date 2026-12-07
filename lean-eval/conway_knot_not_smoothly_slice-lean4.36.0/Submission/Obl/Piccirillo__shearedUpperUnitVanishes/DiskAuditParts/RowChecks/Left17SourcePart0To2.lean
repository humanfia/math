-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left17SourcePart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left17
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left17SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left17SourcePart0At0 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 0 256 = true := by decide +kernel

private theorem left17SourcePart0At256 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 256 256 = true := by decide +kernel

theorem left17SourcePart0 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left17SourcePart0At0 left17SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left17SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left17SourcePart1At512 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 512 256 = true := by decide +kernel

private theorem left17SourcePart1At768 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 768 256 = true := by decide +kernel

theorem left17SourcePart1 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left17SourcePart1At512 left17SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left17SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left17SourcePart2 : audit (checkOld (left17Cache.ops left17Crossing left17Layout) left16Reduced left17Expanded left17Chart) 1024 28 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
