-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Left25SourcePart4.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Left25
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Left24

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Left25SourcePart4.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem left25SourcePart4 : audit (checkOld (left25Cache.ops left25Crossing left25Layout) left24Reduced left25Expanded left25Chart) 2048 206 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
