-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right31SourcePart8To10.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31SourcePart8At4096 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 4096 256 = true := by decide +kernel

private theorem right31SourcePart8At4352 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 4352 256 = true := by decide +kernel

theorem right31SourcePart8 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 4096 512 = true :=
  @audit_join _ 4096 256 256 right31SourcePart8At4096 right31SourcePart8At4352

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart9.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem right31SourcePart9At4608 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 4608 256 = true := by decide +kernel

private theorem right31SourcePart9At4864 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 4864 256 = true := by decide +kernel

theorem right31SourcePart9 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 4608 512 = true :=
  @audit_join _ 4608 256 256 right31SourcePart9At4608 right31SourcePart9At4864

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end

section

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right31SourcePart10.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right31SourcePart10 : audit (checkOld (right31Cache.ops right31Crossing right31Layout) right30Reduced right31Expanded right31Chart) 5120 32 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

end
