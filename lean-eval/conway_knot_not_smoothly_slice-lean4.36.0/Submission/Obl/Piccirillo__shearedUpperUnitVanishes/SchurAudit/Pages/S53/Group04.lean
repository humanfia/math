-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pages/S53/Group04.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S53.Base

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S53

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem expanded16 : expandedBlock 1024 64 = true := by decide +kernel

theorem reduced16 : reducedBlock 1024 64 = true := by decide +kernel

theorem expanded17 : expandedBlock 1088 64 = true := by decide +kernel

theorem reduced17 : reducedBlock 1088 64 = true := by decide +kernel

theorem expanded18 : expandedBlock 1152 64 = true := by decide +kernel

theorem reduced18 : reducedBlock 1152 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S53
