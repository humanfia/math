-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Records/S45.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Checks.S45To48
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ViewChecks.S45To48
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right14

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S45
open DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem record : Record stage right14Products right14Expanded right14Reduced where
  certified := certified
  input := Views.S45.expanded_checked
  output := Views.S45.reduced_checked
  names := ⟨by decide +kernel,by decide +kernel⟩
  product := rfl
  xmark := boundOfMarkOK (by decide +kernel)
  ymark := boundOfMarkOK (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S45
