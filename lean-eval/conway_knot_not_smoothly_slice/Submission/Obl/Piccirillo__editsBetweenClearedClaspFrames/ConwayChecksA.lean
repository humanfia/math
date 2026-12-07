import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.LocalExchange

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.KirbyMovieChecks Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem onConwaySide_check0 : LocalStage onConwaySide 0 := by
  constructor <;> decide +kernel

theorem onConwaySide_check1 : LocalStage onConwaySide 1 := by
  constructor <;> decide +kernel

theorem onConwaySide_check2 : LocalStage onConwaySide 2 := by
  constructor <;> decide +kernel

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
