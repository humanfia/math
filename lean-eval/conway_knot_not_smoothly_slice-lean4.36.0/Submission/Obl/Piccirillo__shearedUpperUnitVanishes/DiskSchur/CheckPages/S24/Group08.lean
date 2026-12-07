-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/CheckPages/S24/Group08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S24

/- From this LOT tree, o059/x0206 at c89802c, DiskSchur/Checks/S24.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S24

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem run32 : stage.blockCheck 2048 64 = true := by decide +kernel

theorem info32 : stage.metadata 2048 64 = true := by decide +kernel

theorem run33 : stage.blockCheck 2112 64 = true := by decide +kernel

theorem info33 : stage.metadata 2112 64 = true := by decide +kernel

theorem run34 : stage.blockCheck 2176 64 = true := by decide +kernel

theorem info34 : stage.metadata 2176 64 = true := by decide +kernel

theorem run35 : stage.blockCheck 2240 64 = true := by decide +kernel

theorem info35 : stage.metadata 2240 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S24
