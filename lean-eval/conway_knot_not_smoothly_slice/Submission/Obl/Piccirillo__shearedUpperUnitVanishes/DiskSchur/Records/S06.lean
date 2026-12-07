-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Records/S06.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Checks.S05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ViewChecks.S05To08
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Left06

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06
open DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem record : Record stage left06Products left06Expanded left06Reduced where
  certified := certified
  input := Views.S06.expanded_checked
  output := Views.S06.reduced_checked
  names := ⟨by decide +kernel,by decide +kernel⟩
  product := rfl
  xmark := boundOfMarkOK (by decide +kernel)
  ymark := boundOfMarkOK (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S06
