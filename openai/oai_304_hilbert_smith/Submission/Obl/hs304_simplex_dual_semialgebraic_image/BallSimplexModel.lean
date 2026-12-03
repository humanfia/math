-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/BallSimplexModel.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.AffineSimplexModels

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open Set Metric Topology Filter
open scoped Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_polyhedral_sphere_approx

noncomputable section

/-- The literal closed boundary of the specified compact ball. -/
def ballBoundarySet (m : ℕ) : Set (TestSpace.closedBall m).top :=
  {x | x.val ∈ sphere (0 : EuclideanSpace ℝ (Fin m)) 1}

def sphereBallBoundaryHomeomorph (m : ℕ) :
    ↥(sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ≃ₜ ↥(ballBoundarySet m) where
  toFun x := ⟨⟨x.val, sphere_subset_closedBall x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma simplexBoundary_subset {m : ℕ}
    (b : AffineBasis (Fin (m + 1)) ℝ (Fin m → ℝ)) :
    (boundaryComplex b).space ⊆ (fullSimplexComplex b).space := by
  rw [boundaryComplex_space, fullSimplexComplex_space]
  exact frontier_subset_closure.trans
    ((Set.finite_range b).isCompact_convexHull ℝ).isClosed.closure_eq.subset

/-- The ball and its closed boundary are modelled simultaneously, so the
inclusion map used in the relative constant-sheaf triangle is preserved. -/
structure SimplexBallPair (m : ℕ)
    (b : AffineBasis (Fin (m + 1)) ℝ (Fin m → ℝ)) where
  full : ↥(fullSimplexComplex b).space ≃ₜ (TestSpace.closedBall m).top
  boundary : ↥(boundaryComplex b).space ≃ₜ ↥(ballBoundarySet m)
  compatible : ∀ x : ↥(boundaryComplex b).space,
    full ⟨x.val, simplexBoundary_subset b x.property⟩ = (boundary x).val

/-- Gauge rescaling supplies a compatible pair of actual homeomorphisms in
every dimension, including the zero-dimensional simplex with empty boundary. -/
def simplexBallPair (m : ℕ)
    (b : AffineBasis (Fin (m + 1)) ℝ (Fin m → ℝ))
    (h0 : (0 : Fin m → ℝ) ∈ interior (convexHull ℝ (Set.range b))) :
    SimplexBallPair m b := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let s := e '' convexHull ℝ (Set.range b)
  have hc : Convex ℝ s := (convex_convexHull ℝ _).linear_image e.toLinearMap
  have hk : IsCompact s :=
    ((Set.finite_range b).isCompact_convexHull ℝ).image e.continuous
  have hs0 : s ∈ 𝓝 0 := by
    apply mem_interior_iff_mem_nhds.mp
    rw [show s = e.toHomeomorph '' convexHull ℝ (Set.range b) from rfl,
      ← e.toHomeomorph.image_interior]
    exact ⟨0, h0, map_zero e⟩
  let h := gaugeRescaleHomeomorph s (ball (0 : EuclideanSpace ℝ (Fin m)) 1) hc hs0
    (NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded)
    (convex_ball 0 1) (ball_mem_nhds _ (by norm_num))
    (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin m)) 1)
  have hi : h '' interior s = ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simpa only [isOpen_ball.interior_eq] using
      image_gaugeRescaleHomeomorph_interior hc hs0
        (NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded)
        (convex_ball 0 1) (ball_mem_nhds 0 (by norm_num))
        (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin m)) 1)
  have hcl : h '' s = closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simpa only [hk.isClosed.closure_eq, closure_ball (0 : EuclideanSpace ℝ (Fin m))
        (by norm_num : (1 : ℝ) ≠ 0)] using
      image_gaugeRescaleHomeomorph_closure hc hs0
        (NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded)
        (convex_ball 0 1) (ball_mem_nhds 0 (by norm_num))
        (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin m)) 1)
  have hfr : h '' frontier s = sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [← closure_sdiff_interior, image_sdiff h.injective, hk.isClosed.closure_eq,
      hi, hcl, closedBall_sdiff_ball]
  let q := e.toHomeomorph.trans h
  have hfull : q '' (fullSimplexComplex b).space =
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change (h ∘ e.toHomeomorph) '' _ = _
    rw [Set.image_comp, fullSimplexComplex_space]
    exact hcl
  have hboundary : q '' (boundaryComplex b).space =
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    change (h ∘ e.toHomeomorph) '' _ = _
    rw [Set.image_comp, boundaryComplex_space, e.toHomeomorph.image_frontier]
    exact hfr
  exact
    { full := (q.image _).trans (Homeomorph.setCongr hfull)
      boundary := ((q.image _).trans (Homeomorph.setCongr hboundary)).trans
        (sphereBallBoundaryHomeomorph m)
      compatible := fun _ => Subtype.ext rfl }

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
