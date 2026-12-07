import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.LocalExchange

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.KirbyMovieChecks Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem onTwistedSide_check0 : LocalStage onTwistedSide 0 := by
  constructor <;> decide +kernel

theorem onTwistedSide_check1 : LocalStage onTwistedSide 1 := by
  constructor <;> decide +kernel

theorem onTwistedSide_check2 : LocalStage onTwistedSide 2 := by
  constructor <;> decide +kernel

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
