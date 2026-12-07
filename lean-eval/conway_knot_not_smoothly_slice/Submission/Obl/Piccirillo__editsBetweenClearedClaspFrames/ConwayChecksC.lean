import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.ConwayChecksB

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.KirbyMovieChecks Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
set_option Elab.async false

theorem onConwaySide_check6 : LocalStage onConwaySide 6 := by
  constructor <;> decide +kernel

theorem onConwaySide_check7 : LocalStage onConwaySide 7 := by
  constructor <;> decide +kernel

theorem onConwaySide_check8 : LocalStage onConwaySide 8 := by
  constructor <;> decide +kernel

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
