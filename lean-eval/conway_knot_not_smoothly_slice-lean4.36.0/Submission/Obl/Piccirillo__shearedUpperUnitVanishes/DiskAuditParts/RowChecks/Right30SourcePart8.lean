-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right30SourcePart8.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right30
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29

/- Ported from this LOT tree, o134/x0351, e7a49bd, DiskAuditParts/RowChecks/Right30SourcePart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right30SourcePart8 : audit (checkOld (right30Cache.ops right30Crossing right30Layout) right29Reduced right30Expanded right30Chart) 4096 37 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
