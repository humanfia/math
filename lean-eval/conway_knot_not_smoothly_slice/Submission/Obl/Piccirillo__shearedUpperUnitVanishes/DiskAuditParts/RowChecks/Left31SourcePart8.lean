-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left31SourcePart8.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left31
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left30

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left31SourcePart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

private theorem left31SourcePart8At4096 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 4096 256 = true := by decide +kernel

private theorem left31SourcePart8At4352 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 4352 44 = true := by decide +kernel

theorem left31SourcePart8 : audit (checkOld (left31Cache.ops left31Crossing left31Layout) left30Reduced left31Expanded left31Chart) 4096 300 = true :=
  @audit_join _ 4096 256 44 left31SourcePart8At4096 left31SourcePart8At4352

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
