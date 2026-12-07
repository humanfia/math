import Submission.Obl.SphereFlow__surface_poisson_normalization.Algebra

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

lemma inner_eq_coordinates_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 2) ℝ V) (u v : V) :
    inner ℝ u v = e.repr u 0 * e.repr v 0 + e.repr u 1 * e.repr v 1 := by
  rw [← e.repr.inner_map_map u v]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The trace of a symmetric bilinear form expressed in an arbitrary basis of
a Euclidean plane, after clearing the Gram determinant. -/
lemma bilinear_trace_expansion
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, Q u v = Q v u)
    (u v : V) (a b c d : ℝ) :
    (c ^ 2 + d ^ 2) * Q (a • u + b • v) (a • u + b • v) -
      2 * (a * c + b * d) * Q (a • u + b • v) (c • u + d • v) +
      (a ^ 2 + b ^ 2) * Q (c • u + d • v) (c • u + d • v) =
    (a * d - b * c) ^ 2 * (Q u u + Q v v) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hsymm v u]
  ring

end Submission.Obl.SphereFlow__surface_poisson_normalization
