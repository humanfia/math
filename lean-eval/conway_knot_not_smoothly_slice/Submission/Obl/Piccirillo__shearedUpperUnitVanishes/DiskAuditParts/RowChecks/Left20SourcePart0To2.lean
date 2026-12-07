-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left20SourcePart0To2.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left20
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left19

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left20SourcePart0.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left20SourcePart0At0 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 0 256 = true := by decide +kernel

private theorem left20SourcePart0At256 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 256 256 = true := by decide +kernel

theorem left20SourcePart0 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 0 512 = true :=
  @audit_join _ 0 256 256 left20SourcePart0At0 left20SourcePart0At256

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left20SourcePart1.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left20SourcePart1At512 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 512 256 = true := by decide +kernel

private theorem left20SourcePart1At768 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 768 256 = true := by decide +kernel

theorem left20SourcePart1 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 512 512 = true :=
  @audit_join _ 512 256 256 left20SourcePart1At512 left20SourcePart1At768

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left20SourcePart2.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left20SourcePart2At1024 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 1024 256 = true := by decide +kernel

private theorem left20SourcePart2At1280 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 1280 32 = true := by decide +kernel

theorem left20SourcePart2 : audit (checkOld (left20Cache.ops left20Crossing left20Layout) left19Reduced left20Expanded left20Chart) 1024 288 = true :=
  @audit_join _ 1024 256 32 left20SourcePart2At1024 left20SourcePart2At1280

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
