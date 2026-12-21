import Submission.Obl.k4_scalar_grid_cartesian_field.CoreScalarBudget

namespace Submission.Obl.k4_scalar_grid_cartesian_field

noncomputable def coreTimeErrorConstant (M : ℕ) (R Cp : ℝ) : ℝ :=
  1 + R + 2 * ((M : ℝ) + 1) * M * Cp * 32 ^ M + 2 * ((M : ℝ) + 1) * 32 ^ M

noncomputable def coreErrorConstant (M : ℕ) (R Cp Cm A : ℝ) : ℝ :=
  1 + coreTimeErrorConstant M R Cp * (1 + A) ^ 2 + 4 * Cm * A ^ 2

def coreErrorPower (M w : ℕ) : ℕ := 3 * M + 1 + 2 * w

noncomputable def coreInterpolationError (M w : ℕ) (R Cp Cm A Λ ε : ℝ) : ℝ :=
  ε + (ε + (R * Λ * ε + ((M : ℝ) + 1) * M * (Cp * Λ) * (32 * Λ ^ 3) ^ M * (2 * ε)) +
      2 * ((M : ℝ) + 1) * ε * (32 * Λ ^ 3) ^ M) *
    (1 + 2 * (A * Λ ^ w) + (A * Λ ^ w) ^ 2) +
    Cm * ((ε + Λ) * (A * Λ ^ w) ^ 2) * (2 * ε)

/-- Every term of the actual timed-mesh interpolation error has a fixed common monomial bound. -/
theorem core_interpolation_error_bound (M w : ℕ) {R Cp Cm A Λ ε : ℝ}
    (hR : 0 ≤ R) (hCp : 0 ≤ Cp) (hCm : 0 ≤ Cm) (hA : 0 ≤ A)
    (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) (hεone : ε ≤ 1) :
    coreInterpolationError M w R Cp Cm A Λ ε ≤
      coreErrorConstant M R Cp Cm A * Λ ^ coreErrorPower M w * ε := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have htime : (32 * Λ ^ 3) ^ M = 32 ^ M * Λ ^ (3 * M) := by simp only [mul_pow, pow_mul]
  have ht1 : 1 ≤ Λ ^ (3 * M + 1) := one_le_pow₀ hΛ
  have htΛ : Λ ≤ Λ ^ (3 * M + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hΛ (show 1 ≤ 3 * M + 1 by omega)
  have htt : Λ ^ (3 * M) ≤ Λ ^ (3 * M + 1) := pow_le_pow_right₀ hΛ (by omega)
  have hinner : ε + (R * Λ * ε + ((M : ℝ) + 1) * M * (Cp * Λ) * (32 * Λ ^ 3) ^ M * (2 * ε)) +
      2 * ((M : ℝ) + 1) * ε * (32 * Λ ^ 3) ^ M ≤
      coreTimeErrorConstant M R Cp * Λ ^ (3 * M + 1) * ε := by
    calc
      _ = (1 + R * Λ + (2 * ((M : ℝ) + 1) * M * Cp * 32 ^ M) * Λ ^ (3 * M + 1) +
          (2 * ((M : ℝ) + 1) * 32 ^ M) * Λ ^ (3 * M)) * ε := by rw [htime, pow_add]; ring
      _ ≤ (Λ ^ (3 * M + 1) + R * Λ ^ (3 * M + 1) +
          (2 * ((M : ℝ) + 1) * M * Cp * 32 ^ M) * Λ ^ (3 * M + 1) +
          (2 * ((M : ℝ) + 1) * 32 ^ M) * Λ ^ (3 * M + 1)) * ε := by gcongr
      _ = _ := by unfold coreTimeErrorConstant; ring
  have hw1 : 1 ≤ Λ ^ (2 * w) := one_le_pow₀ hΛ
  have hww : Λ ^ w ≤ Λ ^ (2 * w) := pow_le_pow_right₀ hΛ (by omega)
  have hsq : (A * Λ ^ w) ^ 2 = A ^ 2 * Λ ^ (2 * w) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm w 2]
  have hquad : 1 + 2 * (A * Λ ^ w) + (A * Λ ^ w) ^ 2 ≤ (1 + A) ^ 2 * Λ ^ (2 * w) := by
    rw [hsq]
    calc
      _ ≤ Λ ^ (2 * w) + 2 * (A * Λ ^ (2 * w)) + A ^ 2 * Λ ^ (2 * w) := by gcongr
      _ = _ := by ring
  have heΛ : ε + Λ ≤ 2 * Λ := by linarith
  have hmove : Cm * ((ε + Λ) * (A * Λ ^ w) ^ 2) * (2 * ε) ≤
      (4 * Cm * A ^ 2) * Λ ^ coreErrorPower M w * ε := by
    calc
      _ ≤ Cm * ((2 * Λ) * (A ^ 2 * Λ ^ (2 * w))) * (2 * ε) := by rw [hsq]; gcongr
      _ = (4 * Cm * A ^ 2) * Λ ^ (2 * w + 1) * ε := by rw [pow_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hε
        apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * Cm * A ^ 2)
        exact pow_le_pow_right₀ hΛ (by unfold coreErrorPower; omega)
  have hCtime : 0 ≤ coreTimeErrorConstant M R Cp := by unfold coreTimeErrorConstant; positivity
  have hεpower : ε ≤ Λ ^ coreErrorPower M w * ε := by
    exact le_mul_of_one_le_left hε (one_le_pow₀ hΛ)
  unfold coreInterpolationError
  calc
    _ ≤ ε + (coreTimeErrorConstant M R Cp * Λ ^ (3 * M + 1) * ε) *
        ((1 + A) ^ 2 * Λ ^ (2 * w)) + (4 * Cm * A ^ 2) * Λ ^ coreErrorPower M w * ε := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul hinner hquad (by positivity) (by positivity))) hmove
    _ = ε + (coreTimeErrorConstant M R Cp * (1 + A) ^ 2) * Λ ^ coreErrorPower M w * ε +
        (4 * Cm * A ^ 2) * Λ ^ coreErrorPower M w * ε := by unfold coreErrorPower; rw [pow_add]; ring
    _ ≤ Λ ^ coreErrorPower M w * ε +
        (coreTimeErrorConstant M R Cp * (1 + A) ^ 2) * Λ ^ coreErrorPower M w * ε +
        (4 * Cm * A ^ 2) * Λ ^ coreErrorPower M w * ε := by linarith
    _ = _ := by unfold coreErrorConstant; ring

/-- The field norm needed for coefficient control has the same fixed amplification power. -/
theorem core_field_norm_bound (w : ℕ) {A Λ ε : ℝ}
    (hA : 0 ≤ A) (hΛ : 1 ≤ Λ) (hεone : ε ≤ 1) :
    (ε + Λ) * (A * Λ ^ w) ^ 2 ≤ (2 * A ^ 2) * Λ ^ (2 * w + 1) := by
  have hεΛ : ε + Λ ≤ 2 * Λ := by linarith
  calc
    _ ≤ (2 * Λ) * (A * Λ ^ w) ^ 2 := mul_le_mul_of_nonneg_right hεΛ (sq_nonneg _)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm w 2, pow_add]; ring

/-- Combining component fits with the original directional equation costs just one additional budget power. -/
theorem core_directional_error_bound (q : ℕ) {C Λ ε : ℝ}
    (hC : 0 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) :
    ε + (1 + Λ) * (C * Λ ^ q * ε) ≤ (1 + 2 * C) * Λ ^ (q + 1) * ε := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hscale : 1 ≤ Λ ^ (q + 1) := one_le_pow₀ hΛ
  calc
    _ ≤ Λ ^ (q + 1) * ε + (2 * Λ) * (C * Λ ^ q * ε) := by
      apply add_le_add (le_mul_of_one_le_left hε hscale)
      exact mul_le_mul_of_nonneg_right (by linarith : 1 + Λ ≤ 2 * Λ) (by positivity)
    _ = _ := by rw [pow_add]; ring

end Submission.Obl.k4_scalar_grid_cartesian_field
