import Mathlib
import Submission.Lib.SurgeryVertex
import Submission.Obl.Surgery__movingMeridianMoment.EndDensities

/-! The calibrated moving-ball family has a unit absolute meridian moment for every admissible flag. -/

open Submission.Obl.Surgery__movingMeridianMoment in
theorem Submission.Surgery.movingMeridianMoment : ∃ M : Submission.Lib.SurgeryVertex.Moving, ∀ F : Submission.Lib.SurgeryVertex.Moving.Flags M, Submission.Lib.SurgeryVertex.Moving.moment M F ≠ 0 := by
  obtain ⟨M⟩ := CoherentDeletions.exists_motion
  refine ⟨M, fun F h ↦ ?_⟩
  simpa [h] using EndDensities.abs_moment M F
