-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/CheckPages/S16/Group04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S16

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S16.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S16

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem run16 : stage.blockCheck 1024 64 = true := by decide +kernel

theorem info16 : stage.metadata 1024 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S16
