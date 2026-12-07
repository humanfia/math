import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.TwistedChecksB

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.KirbyMovieChecks Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem onTwistedSide_check6 : LocalStage onTwistedSide 6 := by
  constructor <;> decide +kernel

theorem onTwistedSide_check7 : LocalStage onTwistedSide 7 := by
  constructor <;> decide +kernel

theorem onTwistedSide_check8 : LocalStage onTwistedSide 8 := by
  constructor <;> decide +kernel

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
