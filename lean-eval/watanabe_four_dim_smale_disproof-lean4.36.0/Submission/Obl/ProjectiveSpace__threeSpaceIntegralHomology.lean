import Mathlib
import Submission.Lib.LoopClutching
import Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology.Computation

/-- The integral homology of complex projective three-space through dimension six. -/
theorem Submission.ProjectiveSpace.threeSpaceIntegralHomology :
    ∀ j : ℕ, j ≤ 6 →
      (Even j → Nonempty (Submission.Lib.LoopClutching.H
        (Projectivization ℂ (EuclideanSpace ℂ (Fin 4))) j ≃+ ℤ)) ∧
      (Odd j → Subsingleton (Submission.Lib.LoopClutching.H
        (Projectivization ℂ (EuclideanSpace ℂ (Fin 4))) j)) := by
  intro j hj
  exact Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology.projectiveHomology_through_top
    (E := EuclideanSpace ℂ (Fin 4)) 3 (by simp) j hj
