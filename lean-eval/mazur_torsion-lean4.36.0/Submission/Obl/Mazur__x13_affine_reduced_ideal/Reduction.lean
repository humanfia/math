import Submission.Obl.Mazur__x13_affine_reduced_ideal.Pair
namespace Submission.Obl.Mazur__x13_affine_reduced_ideal
open Polynomial Submission.Lib.LevelThirteenDescent
/-- Lift the ordinate near the monic cubic part of the sextic. This cancels the
leading term of the norm even when the first generator has degree exactly three. -/
lemma smaller_pair {u v : ℚ[X]} (hdeg : 2 < u.natDegree) (hdvd : u ∣ curvePolynomial - v ^ 2) :
    ∃ t s : ℚ[X], t.natDegree < u.natDegree ∧ t ∣ curvePolynomial - s ^ 2 ∧
      SameIdealClass (pairIdeal u v) (pairIdeal t s) := by
  let h : ℚ[X] := X ^ 3 + X ^ 2 + 1
  let r := (v - h) % u
  let w := h + r
  have hvw : u ∣ v - w := by
    refine ⟨(v - h) / u, ?_⟩
    dsimp only [w, r]
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring
  have hn : (curvePolynomial - w ^ 2).natDegree < 2 * u.natDegree := by
    have hr : r.natDegree < u.natDegree := natDegree_mod_lt _ (by omega)
    have hh : h.natDegree ≤ 3 := by dsimp [h]; compute_degree
    have hd : (h + h + r).natDegree ≤ u.natDegree := by
      apply (natDegree_add_le _ _).trans (max_le _ hr.le)
      exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    have hsmall : (4 * X * (X + 1) : ℚ[X]).natDegree ≤ 2 := by compute_degree
    have he : curvePolynomial - w ^ 2 = 4 * X * (X + 1) - r * (h + h + r) := by
      dsimp only [w, curvePolynomial, h]
      ring
    rw [he]
    apply (natDegree_sub_le _ _).trans_lt (max_lt (by omega) ?_)
    exact natDegree_mul_le.trans_lt (by omega)
  have hdiv : u ∣ curvePolynomial - w ^ 2 := by
    rw [show curvePolynomial - w ^ 2 = (curvePolynomial - v ^ 2) + (v - w) * (v + w) by ring]
    exact dvd_add hdvd (dvd_mul_of_dvd_left hvw _)
  obtain ⟨t, ht⟩ := hdiv
  have htdiv : t ∣ curvePolynomial - (-w) ^ 2 := ⟨u, by rw [neg_sq, ht, mul_comm]⟩
  have hu := ne_zero_of_dvd_ne_zero (curve_sub_sq_ne_zero v) hdvd
  have htne := ne_zero_of_dvd_ne_zero (curve_sub_sq_ne_zero (-w)) htdiv
  rw [ht, natDegree_mul hu htne] at hn
  refine ⟨t, -w, by omega, htdiv, ?_⟩
  rw [pairIdeal_congr hvw]
  exact class_complement hu ht
lemma reduce_pair {u v : ℚ[X]} (hdvd : u ∣ curvePolynomial - v ^ 2) :
    ∃ t s : ℚ[X], t.Monic ∧ t.natDegree ≤ 2 ∧ t ∣ curvePolynomial - s ^ 2 ∧
      SameIdealClass (pairIdeal u v) (pairIdeal t s) := by
  by_cases h : u.natDegree ≤ 2
  · refine ⟨normalize u, v, monic_normalize (ne_zero_of_dvd_ne_zero (curve_sub_sq_ne_zero v) hdvd),
      by simpa only [natDegree_normalize] using h, normalize_dvd_iff.mpr hdvd, ?_⟩
    rw [pairIdeal_normalize]
    exact ⟨1, 1, rfl⟩
  · obtain ⟨t, s, hlt, hdiv, hc⟩ := smaller_pair (lt_of_not_ge h) hdvd
    obtain ⟨a, b, ha, hdeg, hab, he⟩ := reduce_pair hdiv
    exact ⟨a, b, ha, hdeg, hab, class_trans hc he⟩
termination_by u.natDegree
decreasing_by exact hlt
end Submission.Obl.Mazur__x13_affine_reduced_ideal
