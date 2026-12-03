-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/SimplexSource.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.BallSourceTransport
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.FaceParametrization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open CategoryTheory
open Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_polyhedral_sphere_approx

noncomputable section

local instance simplexSourceDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance simplexSourceTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The generator calculation for any source homeomorphic to a single closed
simplex, conditional only on the specified ball dual normal forms. -/
theorem simplex_source_semialgebraic {j : ℕ} (T : Geometry j)
    (hball : ∀ n : ℕ, ballEnvelope n
      ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj)
    (N : ℕ) (K : _root_.Geometry.SimplicialComplex ℝ (Fin N → ℝ))
    (hK : K.faces.Finite)
    (hsimplex : ∃ s ∈ K.faces, ∀ t ∈ K.faces, t ⊆ s)
    (X : TestSpace) (e : X.top ≃ₜ ↥K.space)
    (Q : TestCategory X.top) (hQ : Nonempty (Q.obj ≅ realConstantComplex X.top))
    (f : C(↥K.space, (TestSpace.sphere (2 * j + 3)).top))
    (hf : PolynomialSet (Fin N ⊕ Fin (2 * j + 3 + 1)) (sphereGraph K f)) :
    semialgebraicObjects (2 * j + 3)
      (((T.push X (TestSpace.sphere (2 * j + 3))
        (f.comp (e : C(X.top, ↥K.space)))).functor.obj ((T.duality X).obj Q)).obj) := by
  obtain ⟨s, hs, hmax⟩ := hsimplex
  let D := faceSimplexData s (K.nonempty_of_mem_faces hs) (K.indep hs)
  have hspace : K.space = convexHull ℝ (s : Set (Fin N → ℝ)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono (hmax t ht) hxt
    · exact K.convexHull_subset_space hs
  let k : ↥(fullSimplexComplex D.basis).space ≃ₜ ↥K.space :=
    D.hullHomeomorph.trans (Homeomorph.setCongr hspace.symm)
  let pair := simplexBallPair D.m D.basis D.centered
  let u : (TestSpace.closedBall D.m).top ≃ₜ X.top :=
    pair.full.symm.trans (k.trans e.symm)
  let g := f.comp (e : C(X.top, ↥K.space))
  let q := g.comp (u : C((TestSpace.closedBall D.m).top, X.top))
  let eL : ↥(boundaryComplex D.basis).space ≃ₜ (ballBoundaryTestSpace D.m).top :=
    { toEquiv := pair.boundary.toEquiv
      continuous_toFun := pair.boundary.continuous
      continuous_invFun := pair.boundary.symm.continuous }
  have hfull : q.comp (pair.full : C(↥(fullSimplexComplex D.basis).space,
      (TestSpace.closedBall D.m).top)) = f.comp (D.toSource K hs) := by
    ext x
    change f (e (e.symm (k (pair.full.symm (pair.full x))))) = f (D.toSource K hs x)
    rw [pair.full.symm_apply_apply, e.apply_symm_apply]
    rfl
  have hboundary : (q.comp (ballBoundaryInclusion D.m)).comp
      (eL : C(↥(boundaryComplex D.basis).space, (ballBoundaryTestSpace D.m).top)) =
      (f.comp (D.toSource K hs)).comp
        (polyhedronInclusion _ _ (simplexBoundary_subset D.basis)) := by
    ext x
    change f (e (e.symm (k (pair.full.symm (pair.boundary x).val)))) =
      f (D.toSource K hs (polyhedronInclusion _ _ (simplexBoundary_subset D.basis) x))
    rw [e.apply_symm_apply]
    have hc : pair.full.symm (pair.boundary x).val =
        ⟨x.val, simplexBoundary_subset D.basis x.property⟩ := by
      simpa only [pair.full.symm_apply_apply] using
        (congrArg pair.full.symm (pair.compatible x)).symm
    rw [hc]
    rfl
  have hp := ball_dual_push_of_models T D.m (hball D.m) q
    D.m (fullSimplexComplex D.basis) (fullSimplexComplex_faces_finite D.basis) pair.full
    (by rw [hfull]; exact D.graph_polynomial K hs f hf)
    D.m (boundaryComplex D.basis) (boundaryComplex_faces_finite D.basis) eL
    (by rw [hboundary]; exact D.boundary_graph_polynomial K hs f hf)
  exact source_dual_push_of_ball_model T X D.m u Q hQ g hp

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
