-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right25SourcePart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right24

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right25SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right25SourcePart0At0 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 0 256 = true := by decide +kernel

private theorem right25SourcePart0At256 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 256 256 = true := by decide +kernel

theorem right25SourcePart0 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 0 512 = true :=
  @audit_join _ 0 256 256 right25SourcePart0At0 right25SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right25SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right25SourcePart1At512 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 512 256 = true := by decide +kernel

private theorem right25SourcePart1At768 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 768 256 = true := by decide +kernel

theorem right25SourcePart1 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 512 512 = true :=
  @audit_join _ 512 256 256 right25SourcePart1At512 right25SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right25SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right25SourcePart2At1024 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 1024 256 = true := by decide +kernel

private theorem right25SourcePart2At1280 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 1280 206 = true := by decide +kernel

theorem right25SourcePart2 : audit (checkOld (right25Cache.ops right25Crossing right25Layout) right24Reduced right25Expanded right25Chart) 1024 462 = true :=
  @audit_join _ 1024 256 206 right25SourcePart2At1024 right25SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
