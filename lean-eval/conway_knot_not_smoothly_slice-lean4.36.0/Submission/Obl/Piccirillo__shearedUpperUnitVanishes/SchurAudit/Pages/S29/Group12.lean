-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Pages/S29/Group12.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.Pages.S29.Base

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S29

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem expanded48 : expandedBlock 3072 64 = true := by decide +kernel

theorem reduced48 : reducedBlock 3072 64 = true := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Views.S29
