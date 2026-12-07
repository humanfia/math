-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pages/S28/Group12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S28.Base

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S28

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem expanded48 : expandedBlock 3072 64 = true := by decide +kernel

theorem reduced48 : reducedBlock 3072 64 = true := by decide +kernel

theorem expanded49 : expandedBlock 3136 64 = true := by decide +kernel

theorem reduced49 : reducedBlock 3136 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S28
