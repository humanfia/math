import Submission.Lib.HS304TestTopology.BallPolyhedron
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.FaceParametrization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compact_cylinder_neutral

open Set Metric
open Submission.Lib.HS304TestTopology

noncomputable section

/-- Interval products of finite-dimensional compact convex bodies have an
actual finite geometric simplex model, by convex-body normalization. -/
theorem finiteSimplex_model_interval_convexBody {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hc : Convex ℝ s) (hi : (interior s).Nonempty) (hk : IsCompact s) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)),
      K.faces.Finite ∧ Nonempty (↥K.space ≃ₜ unitInterval × s) := by
  have hp : (interior ((Icc (0 : ℝ) 1) ×ˢ s)).Nonempty := by
    obtain ⟨x, hx⟩ := hi
    refine ⟨((1 / 2 : ℝ), x), ?_⟩
    rw [interior_prod_eq, interior_Icc]
    exact ⟨by constructor <;> norm_num, hx⟩
  obtain ⟨e⟩ := compact_convexBody_homeomorph_closedBall
    ((Icc (0 : ℝ) 1) ×ˢ s) ((convex_Icc (0 : ℝ) 1).prod hc)
    hp (isCompact_Icc.prod hk) 1 zero_lt_one
  obtain ⟨N, K, hK, ⟨f⟩⟩ := exists_finiteSimplex_model_closedBall (ℝ × V) 1 zero_lt_one
  exact ⟨N, K, hK, ⟨f.trans (e.symm.trans (Homeomorph.Set.prod _ _))⟩⟩

/-- Each simplex prism is itself a compact finite-polyhedron source, including
faces of dimension zero and faces in a larger Euclidean coordinate space. -/
theorem finiteSimplex_model_interval_face {N : ℕ}
    (s : Finset (Fin N → ℝ)) (hne : s.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : s → (Fin N → ℝ))) :
    ∃ (M : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin M → ℝ)),
      K.faces.Finite ∧ Nonempty (↥K.space ≃ₜ unitInterval × convexHull ℝ (s : Set (Fin N → ℝ))) := by
  let S := Submission.Obl.hs304_simplex_dual_semialgebraic_image.faceSimplexData s hne hind
  obtain ⟨M, K, hK, ⟨e⟩⟩ := finiteSimplex_model_interval_convexBody
    (convexHull ℝ (Set.range S.basis)) (convex_convexHull ℝ _)
    ⟨_, S.basis.centroid_mem_interior_convexHull⟩
    ((Set.finite_range S.basis).isCompact_convexHull ℝ)
  let h : convexHull ℝ (Set.range S.basis) ≃ₜ convexHull ℝ (s : Set (Fin N → ℝ)) :=
    (Homeomorph.setCongr (fullSimplexComplex_space S.basis).symm).trans S.hullHomeomorph
  exact ⟨M, K, hK, ⟨e.trans ((Homeomorph.refl unitInterval).prodCongr h)⟩⟩

end
end Submission.Obl.hs304_compact_cylinder_neutral
