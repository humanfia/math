import Mathlib
import ChallengeDeps
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyBands
import Submission.Lib.KirbySplice
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Frames
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ChordComparison
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ShearedBridge
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.spliceFramesOfTorusBand`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__spliceFramesOfTorusBand/`
belong to this obligation.
-/

open Submission.Obl.Piccirillo__spliceFramesOfTorusBand in
theorem Submission.Piccirillo.spliceFramesOfTorusBand : ∃ d e : Submission.Lib.KirbyBands.Diagram, Submission.Lib.KirbyBands.Diagram.Valid d ∧ Submission.Lib.KirbySplice.EndFrame d (Submission.Lib.ConwayTorusBand.knot 0) ∧ Relation.ReflTransGen (fun u w => Submission.Lib.KirbySplice.Edit u w ∧ Submission.Lib.KirbyBands.Diagram.Valid w) d e ∧ Submission.Lib.KirbySplice.EndFrame e (Submission.Lib.ConwayTorusBand.knot 1) := by
  obtain ⟨hv, path⟩ := Submission.Piccirillo.editsBetweenClearedClaspFrames
  have last {d e : Submission.Lib.KirbyBands.Diagram} (valid : d.Valid)
      (h : Submission.Lib.AnnularClaspData.Path d e) : e.Valid := by
    cases h with
    | refl => exact valid
    | tail _ step => exact step.2
  exact frames_of_survivors ⟨hv, path⟩
    (untwisted_survivor_of_simple hv.2.1) (sheared_survivor_of_simple (last hv path).2.2.1)
