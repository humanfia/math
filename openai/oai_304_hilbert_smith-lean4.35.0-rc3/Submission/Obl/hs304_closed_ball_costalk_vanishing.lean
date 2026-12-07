import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_closed_ball_costalk_vanishing.BallInterior
import Submission.Obl.hs304_closed_ball_costalk_vanishing.BoundaryAcyclic
import Submission.Obl.hs304_closed_ball_costalk_vanishing.SectionBridge
set_option linter.unusedVariables false

/-!
# Point costalks on the closed Euclidean ball

The actual injective resolution of the constant sheaf computes the literal derived
Hom from the point skyscraper. Compact-convex slicing and exhaustion give acyclicity
on coordinate orthants. Mayer--Vietoris for supports then concentrates an interior
costalk in the ball dimension. A boundary puncture is a strict half-space region,
so its restriction map has no local relative cohomology in any degree. The final
assembly includes dimension zero and every nonpositive degree.
-/

theorem Submission.hs304_closed_ball_costalk_vanishing : ∀ (n : ℕ) (z : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) (t : ℤ), (t ≠ (n : ℤ) ∨ z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) → Subsingleton ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top z))).obj (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)⟦t⟧) := by
  apply Submission.Obl.hs304_closed_ball_costalk_vanishing.closed_ball_costalk_of_resolution_primitives
  intro n z t hn ht h I s hs hsupp
  by_cases hz : z.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  · exact Submission.Obl.hs304_closed_ball_costalk_vanishing.boundaryResolution_supported_primitive
      n z hz I t ht s hs hsupp
  · have hzball : z.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_ball]
      have hle := Metric.mem_closedBall.mp z.property
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact (hz (Metric.mem_sphere.mpr heq)).elim
    exact Submission.Obl.hs304_closed_ball_costalk_vanishing.ballInteriorResolution_supported_primitive
      n z hzball I t (h.resolve_right hz) s hs hsupp
