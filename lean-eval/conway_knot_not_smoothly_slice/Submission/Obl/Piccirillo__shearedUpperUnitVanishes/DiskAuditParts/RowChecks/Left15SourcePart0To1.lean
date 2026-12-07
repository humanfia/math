-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left15SourcePart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left15
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left14

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left15SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left15SourcePart0At0 : audit (checkOld (left15Cache.ops left15Crossing left15Layout) left14Reduced left15Expanded left15Chart) 0 256 = true := by decide +kernel

private theorem left15SourcePart0At256 : audit (checkOld (left15Cache.ops left15Crossing left15Layout) left14Reduced left15Expanded left15Chart) 256 256 = true := by decide +kernel

theorem left15SourcePart0 : audit (checkOld (left15Cache.ops left15Crossing left15Layout) left14Reduced left15Expanded left15Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left15SourcePart0At0 left15SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left15SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left15SourcePart1At512 : audit (checkOld (left15Cache.ops left15Crossing left15Layout) left14Reduced left15Expanded left15Chart) 512 256 = true := by decide +kernel

private theorem left15SourcePart1At768 : audit (checkOld (left15Cache.ops left15Crossing left15Layout) left14Reduced left15Expanded left15Chart) 768 36 = true := by decide +kernel

theorem left15SourcePart1 : audit (checkOld (left15Cache.ops left15Crossing left15Layout) left14Reduced left15Expanded left15Chart) 512 292 = true :=
  @audit_join _ 512 256 36 left15SourcePart1At512 left15SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
