import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyMarking
import Submission.Lib.KirbyMeridians
import Submission.Lib.MarkedHandles
import Submission.Lib.MeridianModels
import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.Marking

theorem Submission.Piccirillo.axialMarkingOfPiercedTriangle :
    ∀ (r b g : Submission.Lib.KirbyBands.Loop), Submission.Lib.KirbyBands.Diagram.Valid ⟨r,b,g⟩ →
      Submission.Lib.KirbyMeridians.MeridianDisk r b g →
      (∀ x ∈ b ++ g, Submission.Lib.KirbyBands.realPoint x ∉
        convexHull ℝ (Submission.Lib.MarkedHandles.loopImage r)) →
      ∃ J : Bool → LeanEval.KnotTheory.Knot, Submission.Lib.KirbyMarking.Marks ⟨r,b,g⟩ J ∧
        Submission.Lib.MeridianModels.AxialPassage J :=
  fun _ _ _ valid disk clear => Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.axial_marking_of_disk
    valid disk clear
