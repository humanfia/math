-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Records/S52.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Checks.S49To52
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ViewChecks.S52
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskProductData.Right21

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S52
open DiskReplay

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

theorem record : Record stage right21Products right21Expanded right21Reduced where
  certified := certified
  input := Views.S52.expanded_checked
  output := Views.S52.reduced_checked
  names := ⟨by decide +kernel,by decide +kernel⟩
  product := rfl
  xmark := boundOfMarkOK (by decide +kernel)
  ymark := boundOfMarkOK (by decide +kernel)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stages.S52
