import Submission.Obl.iharm_fit_compactness.Basic

namespace Submission.Obl.iharm_step_fitted_velocity_bound

open Submission.Obl.iharm_fit_compactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sandwich bounds and spatial increments control any supporting slope. -/
lemma support_slope_bound {v W : E → ℝ} {x p b : E} {T κ M : ℝ} (hT : 0 < T)
    (hsand : ∀ y : E, v y - κ ^ 2 * T / 2 ≤ W y ∧ W y ≤ v y)
    (hinc : ∀ h : E, ‖h‖ ≤ T → |v (x + h) - v x - inner ℝ p h| ≤ M * T)
    (hsupp : ∀ h : E, W (x + h) - W x ≤ inner ℝ b h + ‖h‖ ^ 2 / (2 * T)) :
    ‖b - p‖ ≤ M + κ ^ 2 / 2 + 1 / 2 := by
  have hlower (h : E) (hh : ‖h‖ ≤ T) :
      -((M + κ ^ 2 / 2 + 1 / 2) * T) ≤ inner ℝ (b - p) h := by
    have hquad : ‖h‖ ^ 2 / (2 * T) ≤ T / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * T)).2
      nlinarith only [pow_le_pow_left₀ (norm_nonneg h) hh 2]
    have hi := neg_le_of_abs_le (hinc h hh)
    have hs := hsupp h
    have h1 := (hsand (x + h)).1
    have h2 := (hsand x).2
    rw [inner_sub_left]
    linarith only [hi, hs, h1, h2, hquad]
  apply norm_le_of_abs_inner_le hT
  intro h hh
  refine abs_le.mpr ⟨hlower h hh, ?_⟩
  have hn := hlower (-h) (by simpa only [norm_neg] using hh)
  rw [inner_neg_right] at hn
  linarith only [hn]

/-- At times beyond twice the step, a forward optimizer is controlled by a support slope. -/
lemma optimizer_velocity_bound {W : E → ℝ} {x p q b : E} {ε T : ℝ}
    (hε : 0 < ε) (hT : 2 * ε < T)
    (hopt : W (x + ε • p) - ε * ‖p‖ ^ 2 / 2 ≤
      W (x + ε • q) - ε * ‖q‖ ^ 2 / 2)
    (hsupp : ∀ h : E, W (x + ε • p + h) - W (x + ε • p) ≤
      inner ℝ b h + ‖h‖ ^ 2 / (2 * T)) :
    ‖q - p‖ ≤ 4 * ‖b - p‖ := by
  have hTp : 0 < T := by linarith
  have hxy : x + ε • p + ε • (q - p) = x + ε • q := by module
  have hs := hsupp (ε • (q - p))
  rw [hxy, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_pow] at hs
  have hnorm : ‖q‖ ^ 2 - ‖p‖ ^ 2 =
      2 * inner ℝ p (q - p) + ‖q - p‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm p q]
    ring
  have hnorm' := congrArg (fun z : ℝ => ε * z / 2) hnorm
  have hcore : ‖q - p‖ ^ 2 / 2 ≤
      inner ℝ (b - p) (q - p) + ε * ‖q - p‖ ^ 2 / (2 * T) := by
    apply (mul_le_mul_iff_right₀ hε).1
    rw [inner_sub_left]
    have heq : ε ^ 2 * ‖q - p‖ ^ 2 / (2 * T) =
        (ε * ‖q - p‖ ^ 2 / (2 * T)) * ε := by ring
    rw [heq] at hs
    linarith only [hs, hopt, hnorm']
  have hfrac : ε * ‖q - p‖ ^ 2 / (2 * T) ≤ ‖q - p‖ ^ 2 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * T)).2
    nlinarith only [mul_le_mul_of_nonneg_right hT.le (sq_nonneg ‖q - p‖)]
  have hcs := (le_abs_self (inner ℝ (b - p) (q - p))).trans
    (abs_real_inner_le_norm (b - p) (q - p))
  have hsq : ‖q - p‖ ^ 2 ≤ 4 * ‖b - p‖ * ‖q - p‖ := by
    linarith only [hcore, hfrac, hcs]
  by_cases hd : 0 < ‖q - p‖
  · have hm := (mul_le_mul_iff_left₀ hd).1
      (show ‖q - p‖ * ‖q - p‖ ≤ (4 * ‖b - p‖) * ‖q - p‖ by
        nlinarith only [hsq])
    exact hm
  · have hz : ‖q - p‖ = 0 := le_antisymm (le_of_not_gt hd) (norm_nonneg _)
    rw [hz]
    positivity

end Submission.Obl.iharm_step_fitted_velocity_bound
