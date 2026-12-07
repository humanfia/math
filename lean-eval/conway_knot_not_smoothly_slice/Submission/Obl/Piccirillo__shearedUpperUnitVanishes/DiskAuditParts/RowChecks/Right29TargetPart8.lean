-- Adapted from LOT o145, 08bbd42e at 08bbd42ec69b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAuditParts/RowChecks/Right29TargetPart8.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCheckedRows
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskStageAudit
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskHints.Right29
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskData.Right28

/- Ported from this LOT tree, o134/x0351 at d024779, DiskAuditParts/RowChecks/Right29TargetPart8.lean. -/

/-! Integer data from the two-disk computation of o145/x0319 (989b770). -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Parts

theorem right29TargetPart8 : audit (CheckedRows.check right29Cache (right29Cache.ops right29Crossing right29Layout) right29Crossing right28Reduced right29Expanded right29Chart) 4096 37 = true := by decide +kernel

end Parts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
