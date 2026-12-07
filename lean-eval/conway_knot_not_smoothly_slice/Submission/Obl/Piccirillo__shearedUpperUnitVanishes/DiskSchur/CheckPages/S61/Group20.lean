-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/CheckPages/S61/Group20.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S61

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S61.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S61

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem run80 : stage.blockCheck 5120 64 = true := by decide +kernel

theorem info80 : stage.metadata 5120 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S61
