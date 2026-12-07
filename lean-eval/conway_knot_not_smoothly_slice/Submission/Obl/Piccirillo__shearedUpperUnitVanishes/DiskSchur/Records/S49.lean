-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Records/S49.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Checks.S49To52
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ViewChecks.S49To51
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right18

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49
open DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem record : Record stage right18Products right18Expanded right18Reduced where
  certified := certified
  input := Views.S49.expanded_checked
  output := Views.S49.reduced_checked
  names := ⟨by decide +kernel,by decide +kernel⟩
  product := rfl
  xmark := boundOfMarkOK (by decide +kernel)
  ymark := boundOfMarkOK (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S49
