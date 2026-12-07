-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right22SourcePart0To1.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right22
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right21

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right22SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right22SourcePart0At0 : audit (checkOld (right22Cache.ops right22Crossing right22Layout) right21Reduced right22Expanded right22Chart) 0 256 = true := by decide +kernel

private theorem right22SourcePart0At256 : audit (checkOld (right22Cache.ops right22Crossing right22Layout) right21Reduced right22Expanded right22Chart) 256 256 = true := by decide +kernel

theorem right22SourcePart0 : audit (checkOld (right22Cache.ops right22Crossing right22Layout) right21Reduced right22Expanded right22Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right22SourcePart0At0 right22SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right22SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right22SourcePart1 : audit (checkOld (right22Cache.ops right22Crossing right22Layout) right21Reduced right22Expanded right22Chart) 512 254 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
