import Mathlib

namespace Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

lemma trace_eq_frame_sum (A : V →ₗ[ℝ] V)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0) :
    LinearMap.trace ℝ V A = ∑ i, inner ℝ (A (e i)) (e i) := by
  have hon : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  rw [LinearMap.trace_eq_sum_inner A b]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [b, OrthonormalBasis.coe_mk] using (real_inner_comm (e i) (A (e i))).symm

lemma mixed_derivative
    (q : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hq : ∀ s u v, q s u v = q s v u)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V)
    (e : Fin (Module.finrank ℝ V) → V)
    (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (hR : ∀ i u v, inner ℝ (R (e i) u v) (e i) = inner ℝ (R (e i) v u) (e i))
    (J : Set ℝ) (t : ℝ)
    (hd : ∀ v, HasDerivWithinAt (fun s => q s v v)
      (-2 * LinearMap.trace ℝ V ((R.flip v).flip v)) J t)
    (u v : V) :
    HasDerivWithinAt (fun s => q s u v)
      (-2 * ∑ i, inner ℝ (R (e i) u v) (e i)) J t := by
  have ht (w : V) : LinearMap.trace ℝ V ((R.flip w).flip w) =
      ∑ i, inner ℝ (R (e i) w w) (e i) := trace_eq_frame_sum _ e he
  have hs : (∑ i, inner ℝ (R (e i) (u + v) (u + v)) (e i)) =
      (∑ i, inner ℝ (R (e i) u u) (e i)) +
      2 * (∑ i, inner ℝ (R (e i) u v) (e i)) +
      (∑ i, inner ℝ (R (e i) v v) (e i)) := by
    simp only [map_add, LinearMap.add_apply, inner_add_left, hR _ v u,
      Finset.sum_add_distrib]
    ring
  convert (((hd (u + v)).sub (hd u)).sub (hd v)).div_const 2 using 1
  · ext s
    change q s u v = (q s (u + v) (u + v) - q s u u - q s v v) / 2
    simp only [map_add, add_apply, hq s v u]
    ring
  · rw [ht, ht, ht, hs]
    ring

end Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge
