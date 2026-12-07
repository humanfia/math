import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.TwistedChecksA

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.KirbyMovieChecks Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem onTwistedSide_check3 : LocalStage onTwistedSide 3 := by
  constructor <;> decide +kernel

theorem onTwistedSide_check4 : LocalStage onTwistedSide 4 := by
  constructor <;> decide +kernel

theorem onTwistedSide_check5 : LocalStage onTwistedSide 5 := by
  constructor <;> decide +kernel

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
