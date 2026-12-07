-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/CheckPages/S60/Group16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S60

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S60.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S60

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem run64 : stage.blockCheck 4096 64 = true := by decide +kernel

theorem info64 : stage.metadata 4096 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S60
