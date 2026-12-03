import Submission.Obl.k4_oss_flat_decay.Energy

/-!
# Final tolerance bounds for original retained edges

The collision argument uses `p = q = h^e`, wedge tolerance `h^(1-4e)`, marginal constant
`2 K^44` and endpoint bound `K²`. Once `50 η ≤ e` and `10 e ≤ ε`, its original-edge count,
coefficient and line-error bounds fit the requested output tolerance for sufficiently small mesh.
-/

namespace Submission.Obl.k4_retained_edge_planar_rigidity

/-- A uniform elementary upper bound for the coefficients after undoing the endpoint dilation. -/
theorem output_coefficients_le {K p : ℝ} (hK : 1 ≤ K) (hp : 0 < p) (hp1 : p ≤ 1) :
    K * ((1 + 2 * K ^ 2) * (4 * (2 * K ^ 44) * K ^ 2 / p) + 2 * K ^ 2) ≤
      26 * K ^ 49 / p := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK3 : K ^ 3 ≤ K ^ 49 := pow_le_pow_right₀ hK (by norm_num)
  rw [le_div_iff₀ hp]
  have heq : K * ((1 + 2 * K ^ 2) * (4 * (2 * K ^ 44) * K ^ 2 / p) + 2 * K ^ 2) * p =
      8 * K ^ 47 + 16 * K ^ 49 + 2 * K ^ 3 * p := by field_simp; ring
  rw [heq]
  have hK47 : K ^ 47 ≤ K ^ 49 := pow_le_pow_right₀ hK (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ K ^ 3)]

/-- One fixed threshold handles all final output bounds, uniformly over smaller input exponents. -/
theorem final_output_budgets {ε e : ℝ} (he : 0 < e) (hε : 10 * e ≤ ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ η : ℝ, 0 ≤ η → 50 * η ≤ e →
      (fun K p q Δ : ℝ =>
        K * ((1 + 2 * K ^ 2) * (4 * (2 * K ^ 44) * K ^ 2 / p) + 2 * K ^ 2) ≤ h ^ (-ε) ∧
        K * (16 * (2 * K ^ 44) * K ^ 2 * Δ / (p * q)) ≤ h ^ (1 - ε) ∧
        h ^ ε ≤ p / K ^ 40)
        (h ^ (-η)) (h ^ e) (h ^ e) (h ^ (1 - 4 * e)) := by
  obtain ⟨h₀, hh₀, hh₀1, hlarge⟩ :=
    Submission.Obl.k4_oss_flat_decay.exists_scale_absorb_constant 32 e he
  refine ⟨h₀, hh₀, hh₀1, ?_⟩
  intro h hh hhh₀ η hη hηe
  have hh1 : h ≤ 1 := hhh₀.le.trans hh₀1
  have hK1 : 1 ≤ h ^ (-η) := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_ge hh hh1 (show -η ≤ 0 by linarith))
  have hp : 0 < h ^ e := Real.rpow_pos_of_pos hh _
  have hp1 : h ^ e ≤ 1 := Real.rpow_le_one hh.le hh1 he.le
  have hconstant : 32 ≤ h ^ (-e) := hlarge h hh hhh₀
  constructor
  · calc (h ^ (-η)) * ((1 + 2 * (h ^ (-η)) ^ 2) *
          (4 * (2 * (h ^ (-η)) ^ 44) * (h ^ (-η)) ^ 2 / h ^ e) + 2 * (h ^ (-η)) ^ 2)
        ≤ 26 * (h ^ (-η)) ^ 49 / h ^ e := output_coefficients_le hK1 hp hp1
      _ = 26 * h ^ (-49 * η - e) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, mul_div_assoc, ← Real.rpow_sub hh]
          congr 2
          ring
      _ ≤ h ^ (-e) * h ^ (-49 * η - e) := by gcongr; linarith
      _ = h ^ (-2 * e - 49 * η) := by rw [← Real.rpow_add hh]; congr 1; ring
      _ ≤ h ^ (-ε) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  constructor
  · have heq : h ^ (-η) * (16 * (2 * (h ^ (-η)) ^ 44) * (h ^ (-η)) ^ 2 *
          h ^ (1 - 4 * e) / (h ^ e * h ^ e)) = 32 * h ^ (1 - 6 * e - 47 * η) := by
      rw [show h ^ (-η) * (16 * (2 * (h ^ (-η)) ^ 44) * (h ^ (-η)) ^ 2 *
          h ^ (1 - 4 * e) / (h ^ e * h ^ e)) =
          32 * ((h ^ (-η)) ^ 47 * h ^ (1 - 4 * e) / (h ^ e * h ^ e)) by ring]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_add hh,
        ← Real.rpow_add hh, ← Real.rpow_sub hh]
      congr 2
      ring
    rw [heq]
    calc 32 * h ^ (1 - 6 * e - 47 * η) ≤ h ^ (-e) * h ^ (1 - 6 * e - 47 * η) := by
          gcongr
      _ = h ^ (1 - 7 * e - 47 * η) := by rw [← Real.rpow_add hh]; congr 1; ring
      _ ≤ h ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  · have heq : h ^ e / (h ^ (-η)) ^ 40 = h ^ (e + 40 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
      congr 1
      ring
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)

end Submission.Obl.k4_retained_edge_planar_rigidity
