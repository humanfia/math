-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/PositiveReduction.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.DegreeZero

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory
open Submission.Lib.HS304SheafWitt

/-- The zero-dimensional ball has empty boundary. -/
theorem zero_ball_not_boundary (z : (TestSpace.closedBall 0).top) :
    z.val ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
  have hz : z.val = 0 := Subsingleton.elim _ _
  simp [hz]

/-- Only positive dimensions and positive cohomological degrees remain in the frozen theorem. -/
theorem closed_ball_costalk_of_positive
    (hpos : ∀ (n : ℕ) (z : (TestSpace.closedBall n).top) (t : ℤ),
      0 < n → 0 < t →
      (t ≠ (n : ℤ) ∨ z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      Subsingleton ((derivedPush
        (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
          (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex (TestSpace.closedBall n).top)⟦t⟧)) :
    ∀ (n : ℕ) (z : (TestSpace.closedBall n).top) (t : ℤ),
      (t ≠ (n : ℤ) ∨ z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      Subsingleton ((derivedPush
        (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
          (realConstantComplex TestSpace.point.top) ⟶
        (realConstantComplex (TestSpace.closedBall n).top)⟦t⟧) := by
  intro n z t h
  by_cases hn : n = 0
  · subst n
    apply zero_ball_costalk z t
    rcases h with h | h
    · simpa using h
    · exact (zero_ball_not_boundary z h).elim
  · rcases lt_trichotomy t 0 with ht | ht | ht
    · exact closed_ball_costalk_negative n z t ht
    · subst t
      exact closed_ball_costalk_degree_zero n hn z
    · exact hpos n z t (Nat.pos_of_ne_zero hn) ht h

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
