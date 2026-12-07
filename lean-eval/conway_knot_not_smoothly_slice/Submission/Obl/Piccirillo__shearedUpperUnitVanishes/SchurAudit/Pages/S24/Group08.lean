-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pages/S24/Group08.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S24.Base

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S24

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem expanded32 : expandedBlock 2048 64 = true := by decide +kernel

theorem reduced32 : reducedBlock 2048 64 = true := by decide +kernel

theorem expanded33 : expandedBlock 2112 64 = true := by decide +kernel

theorem reduced33 : reducedBlock 2112 64 = true := by decide +kernel

theorem expanded34 : expandedBlock 2176 64 = true := by decide +kernel

theorem reduced34 : reducedBlock 2176 64 = true := by decide +kernel

theorem expanded35 : expandedBlock 2240 64 = true := by decide +kernel

theorem reduced35 : reducedBlock 2240 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S24
