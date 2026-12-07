-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right23SourcePart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right23
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right22

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right23SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right23SourcePart0At0 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 0 256 = true := by decide +kernel

private theorem right23SourcePart0At256 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 256 256 = true := by decide +kernel

theorem right23SourcePart0 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right23SourcePart0At0 right23SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right23SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right23SourcePart1At512 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 512 256 = true := by decide +kernel

private theorem right23SourcePart1At768 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 768 256 = true := by decide +kernel

theorem right23SourcePart1 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right23SourcePart1At512 right23SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right23SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right23SourcePart2 : audit (checkOld (right23Cache.ops right23Crossing right23Layout) right22Reduced right23Expanded right23Chart) 1024 160 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
