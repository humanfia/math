-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/CheckPages/S28/Group12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S28

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S28.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S28

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem run48 : stage.blockCheck 3072 64 = true := by decide +kernel

theorem info48 : stage.metadata 3072 64 = true := by decide +kernel

theorem run49 : stage.blockCheck 3136 64 = true := by decide +kernel

theorem info49 : stage.metadata 3136 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S28
