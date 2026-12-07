import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.Rails
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.ConwayChecksC
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.TwistedChecksC


namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
open Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks
open Submission.Lib.AnnularClaspData.Hopf
open scoped Submission.Lib.AnnularClaspData.Hopf
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

theorem conway_checks : ∀ j < 9, LocalStage onConwaySide j := by
  intro j hj
  interval_cases j
  · exact onConwaySide_check0
  · exact onConwaySide_check1
  · exact onConwaySide_check2
  · exact onConwaySide_check3
  · exact onConwaySide_check4
  · exact onConwaySide_check5
  · exact onConwaySide_check6
  · exact onConwaySide_check7
  · exact onConwaySide_check8

theorem twisted_checks : ∀ j < 9, LocalStage onTwistedSide j := by
  intro j hj
  interval_cases j
  · exact onTwistedSide_check0
  · exact onTwistedSide_check1
  · exact onTwistedSide_check2
  · exact onTwistedSide_check3
  · exact onTwistedSide_check4
  · exact onTwistedSide_check5
  · exact onTwistedSide_check6
  · exact onTwistedSide_check7
  · exact onTwistedSide_check8

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
