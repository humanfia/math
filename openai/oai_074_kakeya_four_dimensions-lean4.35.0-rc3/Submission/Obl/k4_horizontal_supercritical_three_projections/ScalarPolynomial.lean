import Submission.Obl.k4_fixed_budget_quadratic_recovery.QuadraticPolynomial

namespace Submission.Obl.k4_horizontal_supercritical_three_projections

open Set MvPolynomial

/-- Angular fullness makes the scalar theorem's moving-interval norm a
coefficient bound with a fixed polynomial loss. -/
theorem scalar_moving_norm_coefficients :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ 2 →
      ∀ H β u v : ℝ, 1 ≤ H → 0 < β → H⁻¹ ≤ β → |u| + |v| ≤ H →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1,
          |eval ![t, u + t * v + β * w] P| ≤ H) →
        ∀ e, |P.coeff e| ≤ C * H ^ 5 := by
  refine ⟨240, by norm_num, ?_⟩
  intro P hP H β u v hH hβ hfull huv hnorm e
  have hH₀ : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hβinv : β⁻¹ ≤ H := by
    apply (inv_le_iff_one_le_mul₀' hβ).mpr
    have h := (inv_le_iff_one_le_mul₀' hH₀).mp hfull
    simpa only [mul_comm] using h
  obtain ⟨c, hc, hcb⟩ :=
    Submission.Obl.k4_fixed_budget_quadratic_recovery.adapted_quadratic_coefficients
      P hP hH huv hβ hβinv hnorm
  rw [Submission.Obl.k4_fixed_budget_quadratic_recovery.polynomial_eq_of_quadratic_values hc]
  have h := Submission.Obl.k4_fixed_budget_quadratic_recovery.quadraticPolynomial_coeff_bound
    (show 0 ≤ 40 * H ^ 5 by positivity) hcb e
  convert h using 1
  ring

end Submission.Obl.k4_horizontal_supercritical_three_projections
