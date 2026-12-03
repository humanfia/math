import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304TestTopology.BallPolyhedron
import Submission.Obl.hs304_verdier_core_stability.SimplexCoordinates
import Submission.Obl.hs304_sset_realization_cw.SimplexBall

set_option autoImplicit false

namespace Submission.Obl.hs304_verdier_core_stability

open Set Metric
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Changing from the sup norm to the Euclidean norm does not change the
homeomorphism type of a finite-dimensional closed ball, including dimension zero. -/
theorem piBall_homeomorph_euclideanBall (n : ℕ) :
    Nonempty (closedBall (0 : Fin n → ℝ) 1 ≃ₜ (TestSpace.closedBall n).top) := by
  let eL : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let e := eL.toHomeomorph
  let S := e '' closedBall (0 : Fin n → ℝ) 1
  have hc : Convex ℝ S := (convex_closedBall (0 : Fin n → ℝ) 1).linear_image eL.toLinearMap
  have hk : IsCompact S := (isCompact_closedBall (0 : Fin n → ℝ) 1).image e.continuous
  have hi : (interior S).Nonempty := by
    rw [show S = e '' closedBall (0 : Fin n → ℝ) 1 from rfl, ← e.image_interior]
    refine ⟨e 0, 0, ?_, rfl⟩
    exact (interior_maximal ball_subset_closedBall isOpen_ball) (mem_ball_self zero_lt_one)
  obtain ⟨h⟩ := Submission.Lib.HS304TestTopology.compact_convexBody_homeomorph_closedBall
    S hc hi hk 1 zero_lt_one
  exact ⟨(e.image _).trans h⟩

/-- Every face of a geometric complex has a finite-dimensional closed-ball model. -/
theorem simplex_exists_closedBall {N : ℕ}
    (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (s : Finset (Fin N → ℝ)) (hs : s ∈ K.faces) :
    ∃ n : ℕ, Nonempty (convexHull ℝ (s : Set (Fin N → ℝ)) ≃ₜ
      (TestSpace.closedBall n).top) := by
  obtain ⟨n, ⟨e⟩⟩ := simplex_exists_stdSimplex K s hs
  obtain ⟨eb⟩ := piBall_homeomorph_euclideanBall n
  exact ⟨n, ⟨e.trans
    ((Submission.Obl.hs304_sset_realization_cw.simplexBallHomeomorph n).symm.trans eb)⟩⟩

end

end Submission.Obl.hs304_verdier_core_stability
