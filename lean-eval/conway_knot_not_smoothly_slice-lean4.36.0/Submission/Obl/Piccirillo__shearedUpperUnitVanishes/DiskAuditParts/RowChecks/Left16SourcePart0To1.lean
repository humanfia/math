-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left16SourcePart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left16
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left16SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left16SourcePart0At0 : audit (checkOld (left16Cache.ops left16Crossing left16Layout) left15Reduced left16Expanded left16Chart) 0 256 = true := by decide +kernel

private theorem left16SourcePart0At256 : audit (checkOld (left16Cache.ops left16Crossing left16Layout) left15Reduced left16Expanded left16Chart) 256 256 = true := by decide +kernel

theorem left16SourcePart0 : audit (checkOld (left16Cache.ops left16Crossing left16Layout) left15Reduced left16Expanded left16Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left16SourcePart0At0 left16SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left16SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left16SourcePart1At512 : audit (checkOld (left16Cache.ops left16Crossing left16Layout) left15Reduced left16Expanded left16Chart) 512 256 = true := by decide +kernel

private theorem left16SourcePart1At768 : audit (checkOld (left16Cache.ops left16Crossing left16Layout) left15Reduced left16Expanded left16Chart) 768 32 = true := by decide +kernel

theorem left16SourcePart1 : audit (checkOld (left16Cache.ops left16Crossing left16Layout) left15Reduced left16Expanded left16Chart) 512 288 = true :=
  @audit_join _ 512 256 32 left16SourcePart1At512 left16SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
