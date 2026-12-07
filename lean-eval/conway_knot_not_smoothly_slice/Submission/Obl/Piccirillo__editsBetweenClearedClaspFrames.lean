import Mathlib
import ChallengeDeps
import Submission.Lib.AnnularClaspData
import Submission.Lib.KirbyBands
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.ChainPath
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.ConwayStart
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.TwistedStart
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.Start
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.Rows
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.editsBetweenClearedClaspFrames`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__editsBetweenClearedClaspFrames/`
belong to this obligation.
-/

open Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames in
theorem Submission.Piccirillo.editsBetweenClearedClaspFrames : Submission.Lib.KirbyBands.Diagram.Valid (Submission.Lib.KirbyBands.Diagram.mk Submission.Lib.AnnularClaspData.Hopf.red (Submission.Lib.AnnularClaspData.Hopf.Clearing.survivor Submission.Lib.AnnularClaspData.Hopf.onConwaySide 9) (Submission.Lib.AnnularClaspData.Hopf.Clearing.fixed Submission.Lib.AnnularClaspData.Hopf.onConwaySide)) ∧ Submission.Lib.AnnularClaspData.Path (Submission.Lib.KirbyBands.Diagram.mk Submission.Lib.AnnularClaspData.Hopf.red (Submission.Lib.AnnularClaspData.Hopf.Clearing.survivor Submission.Lib.AnnularClaspData.Hopf.onConwaySide 9) (Submission.Lib.AnnularClaspData.Hopf.Clearing.fixed Submission.Lib.AnnularClaspData.Hopf.onConwaySide)) (Submission.Lib.KirbyBands.Diagram.mk Submission.Lib.AnnularClaspData.Hopf.red (Submission.Lib.AnnularClaspData.Hopf.Clearing.fixed Submission.Lib.AnnularClaspData.Hopf.onTwistedSide) (Submission.Lib.AnnularClaspData.Hopf.Clearing.survivor Submission.Lib.AnnularClaspData.Hopf.onTwistedSide 9)) := by
  exact assembleWithLocalChecks frame_zero_valid rail_checks onConwaySide_startLink onTwistedSide_startLink
    conway_checks twisted_checks
