-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right24SourcePart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right24
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right23

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right24SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right24SourcePart0At0 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 0 256 = true := by decide +kernel

private theorem right24SourcePart0At256 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 256 256 = true := by decide +kernel

theorem right24SourcePart0 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right24SourcePart0At0 right24SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right24SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right24SourcePart1At512 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 512 256 = true := by decide +kernel

private theorem right24SourcePart1At768 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 768 256 = true := by decide +kernel

theorem right24SourcePart1 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right24SourcePart1At512 right24SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right24SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right24SourcePart2At1024 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 1024 256 = true := by decide +kernel

private theorem right24SourcePart2At1280 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 1280 82 = true := by decide +kernel

theorem right24SourcePart2 : audit (checkOld (right24Cache.ops right24Crossing right24Layout) right23Reduced right24Expanded right24Chart) 1024 338 = true :=
  @audit_join _ 1024 256 82 right24SourcePart2At1024 right24SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
