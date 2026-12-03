import Mathlib

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

theorem exists_small_power {t C : ℝ} (ht : 0 < t) (hC : 0 < C) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → C * ρ ^ t ≤ 1 := by
  let b : ℝ := 1 / C
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b ^ t⁻¹, Real.rpow_pos_of_pos hb _, ?_⟩
  intro ρ hρ hsmall
  have hp : ρ ^ t ≤ b := by
    calc
      ρ ^ t ≤ (b ^ t⁻¹) ^ t := Real.rpow_le_rpow hρ.le hsmall.le ht.le
      _ = b := Real.rpow_inv_rpow hb.le ht.ne'
  calc
    C * ρ ^ t ≤ C * b := mul_le_mul_of_nonneg_left hp hC.le
    _ = 1 := by dsimp [b]; field_simp

theorem regularization_budget {ρ η : ℝ} (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 320)
    (hη : 0 < η) (hη1 : η ≤ 1) {N : ℕ} (hN : 0 < N)
    (hηN : 4 ≤ η * (N : ℝ)) {p b : ℝ}
    (hp0 : 0 ≤ p) (hb0 : 0 ≤ b) (hp : p ≤ 16 / ρ ^ 2) (hb : b ≤ 4 / ρ) :
    (ρ ^ η / (16 * (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 +
      (ρ ^ η) ^ N * (p + b) ≤ ρ ^ η / 8 := by
  have hρ1 : ρ ≤ 1 := by linarith
  have haρ : ρ ≤ ρ ^ η := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hη1)
  have hcut : (ρ ^ η) ^ N ≤ ρ ^ 4 := by
    calc
      (ρ ^ η) ^ N = ρ ^ (η * (N : ℝ)) := by
        rw [Real.rpow_mul hρ.le, Real.rpow_natCast]
      _ ≤ ρ ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hηN
      _ = ρ ^ 4 := by norm_num
  have hcount : p + b ≤ 20 / ρ ^ 2 := by
    have hbin : 4 / ρ ≤ 4 / ρ ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    calc
      p + b ≤ 16 / ρ ^ 2 + 4 / ρ ^ 2 := add_le_add hp (hb.trans hbin)
      _ = 20 / ρ ^ 2 := by ring
  have hdiscard : (ρ ^ η) ^ N * (p + b) ≤ ρ ^ η / 16 := by
    calc
      _ ≤ ρ ^ 4 * (20 / ρ ^ 2) := mul_le_mul hcut hcount (add_nonneg hp0 hb0) (by positivity)
      _ = 20 * ρ ^ 2 := by field_simp
      _ ≤ ρ / 16 := by nlinarith
      _ ≤ ρ ^ η / 16 := div_le_div_of_nonneg_right haρ (by norm_num)
  have hcancel : (ρ ^ η / (16 * (N : ℝ) ^ 2)) * (N : ℝ) ^ 2 = ρ ^ η / 16 := by
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
  rw [hcancel]
  linarith

end Submission.Obl.br3_weighted_projection_of_ren_wang
