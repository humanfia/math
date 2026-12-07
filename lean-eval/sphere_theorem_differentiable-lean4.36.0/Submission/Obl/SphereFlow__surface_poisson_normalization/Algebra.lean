import Mathlib

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

/-- In a two dimensional span, an alternating curvature form is determined by
its value on the spanning pair. -/
lemma alternating_pair_expansion
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hfirst : ∀ u v w z, R u v w z = -R v u w z)
    (hlast : ∀ u v w z, R u v w z = -R u v z w)
    (u v : V) (a b c d : ℝ) :
    R (a • u + b • v) (c • u + d • v) (c • u + d • v) (a • u + b • v) =
      (a * d - b * c) ^ 2 * R u v v u := by
  have h1 (x y z : V) : R x x y z = 0 := by
    have := hfirst x x y z
    linarith
  have h2 (x y z : V) : R x y z z = 0 := by
    have := hlast x y z z
    linarith
  have h3 : R u v u v = -R u v v u := hlast u v u v
  have h4 : R v u u v = R u v v u := by rw [hfirst, h3, neg_neg]
  have h5 : R v u v u = -R u v v u := hfirst v u v u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h1, h2, h3, h4, h5]
  ring

/-- The Gram determinant in an orthonormal basis of a real plane. -/
lemma gram_eq_det_sq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : OrthonormalBasis (Fin 2) ℝ V) (u v : V) :
    inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 =
      (e.repr u 0 * e.repr v 1 - e.repr u 1 * e.repr v 0) ^ 2 := by
  rw [← e.repr.inner_map_map u u, ← e.repr.inner_map_map v v,
    ← e.repr.inner_map_map u v]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  ring

end Submission.Obl.SphereFlow__surface_poisson_normalization
