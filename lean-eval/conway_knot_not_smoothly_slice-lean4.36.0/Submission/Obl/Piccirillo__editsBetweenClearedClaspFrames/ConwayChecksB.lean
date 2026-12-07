import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.ConwayChecksA

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.KirbyMovieChecks Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem onConwaySide_check3 : LocalStage onConwaySide 3 := by
  constructor <;> decide +kernel

theorem onConwaySide_check4 : LocalStage onConwaySide 4 := by
  constructor <;> decide +kernel

theorem onConwaySide_check5 : LocalStage onConwaySide 5 := by
  constructor <;> decide +kernel

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
