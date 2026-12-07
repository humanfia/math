-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pages/S60/Group16.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S60.Base

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S60

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem expanded64 : expandedBlock 4096 64 = true := by decide +kernel

theorem reduced64 : reducedBlock 4096 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S60
