-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left18SourcePart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left18
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left17

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left18SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left18SourcePart0At0 : audit (checkOld (left18Cache.ops left18Crossing left18Layout) left17Reduced left18Expanded left18Chart) 0 256 = true := by decide +kernel

private theorem left18SourcePart0At256 : audit (checkOld (left18Cache.ops left18Crossing left18Layout) left17Reduced left18Expanded left18Chart) 256 256 = true := by decide +kernel

theorem left18SourcePart0 : audit (checkOld (left18Cache.ops left18Crossing left18Layout) left17Reduced left18Expanded left18Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left18SourcePart0At0 left18SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left18SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left18SourcePart1At512 : audit (checkOld (left18Cache.ops left18Crossing left18Layout) left17Reduced left18Expanded left18Chart) 512 256 = true := by decide +kernel

private theorem left18SourcePart1At768 : audit (checkOld (left18Cache.ops left18Crossing left18Layout) left17Reduced left18Expanded left18Chart) 768 244 = true := by decide +kernel

theorem left18SourcePart1 : audit (checkOld (left18Cache.ops left18Crossing left18Layout) left17Reduced left18Expanded left18Chart) 512 500 = true :=
  @audit_join _ 512 256 244 left18SourcePart1At512 left18SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
