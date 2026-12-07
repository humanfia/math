import Mathlib

/-!
# Mass budgets of the narrow stage in powers of `H`

With `1936 ≤ H ≤ N` (for `H = N^λ`, `0 < λ ≤ 1`), `β = H^-5`, `share = H^-10`, `ε_class = H^-13`:
1. `pinned_shading_budget`: the shading budget `β + (K share + 3 #Sl err) ≤ src` holds for a
   source of mass `≥ H^-4`, with `K ≤ 3 H²` and `err = N^-(MS + 20)`, `#Sl ≤ N^MS`;
2. `beta_source_bounds`: `H^-6 ≤ β / 4` and `β ≤ 1`;
3. `retained_mass_numerics`: `H^-12 + H^-13 ≤ β² / 8`;
4. `global_total_numerics`: `H^-19 ≤ (β / 4 / 2) H^-12`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open scoped ENNReal

noncomputable section

/-- **The shading budget.** -/
theorem pinned_shading_budget {N H : ℝ} {K Slcard MS : ℕ} (hH : 1936 ≤ H) (hHN : H ≤ N)
    (hK : (K : ℝ) ≤ 3 * H ^ 2) (hSl : (Slcard : ℝ) ≤ N ^ MS) {src : ℝ≥0∞}
    (hsrc : ENNReal.ofReal (H ^ 4)⁻¹ ≤ src) :
    ENNReal.ofReal (H ^ 5)⁻¹ + ((K : ℝ≥0∞) * ENNReal.ofReal (H ^ 10)⁻¹ +
      3 * (Slcard : ℝ≥0∞) * ENNReal.ofReal (N ^ (MS + 20))⁻¹) ≤ src := by
  have hH0 : 0 < H := by linarith
  have hN0 : 0 < N := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hS1 : (K : ℝ) * (H ^ 10)⁻¹ ≤ 3 * (H ^ 8)⁻¹ := by
    calc (K : ℝ) * (H ^ 10)⁻¹ ≤ 3 * H ^ 2 * (H ^ 10)⁻¹ :=
          mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr (by positivity))
      _ = 3 * (H ^ 8)⁻¹ := by field_simp
  have hS2 : 3 * (Slcard : ℝ) * (N ^ (MS + 20))⁻¹ ≤ (H ^ 8)⁻¹ := by
    have hN8 : H ^ 8 ≤ N ^ 8 := pow_le_pow_left₀ hH0.le hHN 8
    have hN12 : 3 ≤ N ^ 12 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (show (2 : ℝ) ≤ N by linarith) 12
      norm_num at h
      linarith
    calc 3 * (Slcard : ℝ) * (N ^ (MS + 20))⁻¹ ≤ 3 * N ^ MS * (N ^ (MS + 20))⁻¹ := by
          gcongr
      _ = 3 * (N ^ 20)⁻¹ := by rw [pow_add]; field_simp
      _ = 3 * (N ^ 8)⁻¹ / N ^ 12 := by
          rw [show (20 : ℕ) = 8 + 12 by norm_num, pow_add]; field_simp
      _ ≤ 3 * (N ^ 8)⁻¹ / 3 := by gcongr
      _ = (N ^ 8)⁻¹ := by ring
      _ ≤ (H ^ 8)⁻¹ := inv_anti₀ (by positivity) hN8
  have hreal : (H ^ 5)⁻¹ + ((K : ℝ) * (H ^ 10)⁻¹ + 3 * (Slcard : ℝ) * (N ^ (MS + 20))⁻¹) ≤
      (H ^ 4)⁻¹ := by
    have h4 : (H ^ 5)⁻¹ + 4 * (H ^ 8)⁻¹ ≤ (H ^ 4)⁻¹ := by
      rw [show (H ^ 5)⁻¹ + 4 * (H ^ 8)⁻¹ = (H ^ 3 + 4) / H ^ 8 by field_simp,
        show (H ^ 4)⁻¹ = H ^ 4 / H ^ 8 by field_simp]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1936) hH 3]
    linarith
  have h1 : (K : ℝ≥0∞) * ENNReal.ofReal (H ^ 10)⁻¹ = ENNReal.ofReal ((K : ℝ) * (H ^ 10)⁻¹) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have h2 : 3 * (Slcard : ℝ≥0∞) * ENNReal.ofReal (N ^ (MS + 20))⁻¹ =
      ENNReal.ofReal (3 * (Slcard : ℝ) * (N ^ (MS + 20))⁻¹) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_le_ofReal hreal).trans hsrc

/-- **The shading parameter.** -/
theorem beta_source_bounds {H : ℝ} (hH : 1936 ≤ H) :
    (H ^ 6)⁻¹ ≤ (H ^ 5)⁻¹ / 4 ∧ (H ^ 5)⁻¹ ≤ 1 := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  constructor
  · rw [show (H ^ 5)⁻¹ / 4 = (H ^ 6)⁻¹ * (H / 4) by field_simp]
    exact le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hH1)

/-- **Retained mass after class pruning.** -/
theorem retained_mass_numerics {H : ℝ} (hH : 1936 ≤ H) :
    ENNReal.ofReal (H ^ 12)⁻¹ + ENNReal.ofReal (H ^ 13)⁻¹ ≤
      ENNReal.ofReal (((H ^ 5)⁻¹) ^ 2 / 8) := by
  have hH0 : 0 < H := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (H ^ 12)⁻¹ + (H ^ 13)⁻¹ = (H + 1) / H ^ 13 by field_simp,
    show ((H ^ 5)⁻¹) ^ 2 / 8 = H ^ 3 / 8 / H ^ 13 by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1936) hH 2]

/-- **Global physical total.** -/
theorem global_total_numerics {H : ℝ} (hH : 1936 ≤ H) :
    ENNReal.ofReal (H ^ 19)⁻¹ ≤ ENNReal.ofReal ((H ^ 5)⁻¹ / 4 / 2) * ENNReal.ofReal (H ^ 12)⁻¹ := by
  have hH0 : 0 < H := by linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show (H ^ 5)⁻¹ / 4 / 2 * (H ^ 12)⁻¹ = H ^ 2 / 8 / H ^ 19 by field_simp; ring,
    show (H ^ 19)⁻¹ = 1 / H ^ 19 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
