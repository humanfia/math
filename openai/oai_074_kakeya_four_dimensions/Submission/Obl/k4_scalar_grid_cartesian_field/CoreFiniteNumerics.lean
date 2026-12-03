import Submission.Obl.k4_scalar_grid_cartesian_field.CoreScalarBudget

namespace Submission.Obl.k4_scalar_grid_cartesian_field

/-- The concrete two-velocity frame radius has the claimed fixed polynomial bound. -/
theorem core_finite_frame_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) : 2 * (Λ + 1) ^ 2 * Λ ≤ 8 * Λ ^ 3 := by
  have hpow : (Λ + 1) ^ 2 ≤ (2 * Λ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ 2 * (2 * Λ) ^ 2 * Λ := by gcongr
    _ = _ := by ring

/-- Our inverse-polynomial density satisfies the precise cell-grid condition of `core_finite`. -/
theorem core_finite_eta_budget (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    coreEta M Cb Λ * (40 * (4 * Λ + 9) * Λ ^ 3 * coreListBudget M Cb Λ ^ 3 *
      (2 * (2 * (Λ + 1) ^ 2 * Λ) + 2) ^ 2) ≤ 1 := by
  have hΛp : 0 < Λ := by linarith
  have hK := (coreListBudget_bounds M Cb hΛ).2.1
  have hKp : 0 < coreListBudget M Cb Λ := by linarith
  have hη : 0 ≤ coreEta M Cb Λ := by unfold coreEta; positivity
  have hΛ₃ : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
  have hbox : 2 * (2 * (Λ + 1) ^ 2 * Λ) + 2 ≤ 18 * Λ ^ 3 := by
    nlinarith [core_finite_frame_bound hΛ]
  have hboxsq : (2 * (2 * (Λ + 1) ^ 2 * Λ) + 2) ^ 2 ≤ 324 * Λ ^ 6 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (2 * (Λ + 1) ^ 2 * Λ) + 2) hbox 2
    convert h using 1 <;> ring
  have hfactor : 40 * (4 * Λ + 9) * Λ ^ 3 * (2 * (2 * (Λ + 1) ^ 2 * Λ) + 2) ^ 2 ≤
      16 * Λ ^ 2 * (729 * Λ ^ 3) * (361 * Λ ^ 6) := by
    calc
      _ ≤ 40 * (13 * Λ) * Λ ^ 3 * (324 * Λ ^ 6) := by gcongr <;> linarith
      _ = 168480 * Λ ^ 10 := by ring
      _ ≤ 4210704 * Λ ^ 11 := by
        exact mul_le_mul (by norm_num : (168480 : ℝ) ≤ 4210704)
          (pow_le_pow_right₀ hΛ (by norm_num : 10 ≤ 11)) (by positivity) (by norm_num)
      _ = _ := by ring
  have hfull : 40 * (4 * Λ + 9) * Λ ^ 3 * coreListBudget M Cb Λ ^ 3 *
      (2 * (2 * (Λ + 1) ^ 2 * Λ) + 2) ^ 2 ≤
      (16 * Λ ^ 2 * (729 * Λ ^ 3) * (361 * Λ ^ 6)) * coreListBudget M Cb Λ ^ 3 := by
    convert mul_le_mul_of_nonneg_right hfactor (by positivity : 0 ≤ coreListBudget M Cb Λ ^ 3) using 1 <;> ring
  calc
    _ ≤ coreEta M Cb Λ * ((16 * Λ ^ 2 * (729 * Λ ^ 3) * (361 * Λ ^ 6)) * coreListBudget M Cb Λ ^ 3) :=
      mul_le_mul_of_nonneg_left hfull hη
    _ = 1 := by
      unfold coreEta
      field_simp
      <;> ring

/-- The density is in the exact positive unit range required by the finite theorem. -/
theorem core_finite_eta_bounds (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 < coreEta M Cb Λ ∧ coreEta M Cb Λ ≤ 1 := by
  have hΛp : 0 < Λ := by linarith
  have hK₀ := (coreListBudget_bounds M Cb hΛ).1
  have hCη : 1 ≤ coreEtaConstant M Cb := by
    unfold coreEtaConstant
    have hpow : 1 ≤ coreListConstant M Cb ^ 3 := one_le_pow₀ hK₀
    nlinarith
  rw [coreEta_eq M Cb hΛp]
  refine ⟨by positivity, ?_⟩
  apply (div_le_one (by positivity)).mpr
  exact one_le_mul_of_one_le_of_one_le hCη (one_le_pow₀ hΛ)

/-- The precise whole-block mass fraction in `core_finite` is another fixed reciprocal monomial. -/
theorem core_finite_mass_fraction (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    coreEta M Cb Λ ^ ((M + 2) ^ 2) / (32 * Λ ^ 4 * coreListBudget M Cb Λ ^ 3) =
      1 / (coreSourceConstant M Cb * Λ ^ (coreSourcePower M + 2)) := by
  have hK₀ : 0 < coreListConstant M Cb := by unfold coreListConstant; positivity
  have hCη : 0 < coreEtaConstant M Cb := by unfold coreEtaConstant; positivity
  rw [coreEta_eq M Cb hΛ]
  unfold coreListBudget coreSourceConstant coreSourcePower
  simp only [pow_add, pow_mul, mul_pow, div_pow, one_pow]
  field_simp [hK₀.ne', hCη.ne', hΛ.ne']
  <;> ring

/-- The concrete finite theorem's tensor weight is bounded by our common field monomial. -/
theorem core_finite_weight_bound (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ((M : ℝ) + 1) * (2 * (2 * (Λ + 1) ^ 2 * Λ + 2) / coreAnchorGap M Cb Λ) ^ M ≤
      coreFieldConstant M Cb * Λ ^ coreFieldPower M := by
  have hΛp : 0 < Λ := by linarith
  have hΛ₃ : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
  have hK₀ : 0 < coreListConstant M Cb := by unfold coreListConstant; positivity
  have hCη : 0 < coreEtaConstant M Cb := by unfold coreEtaConstant; positivity
  have hCgap : 0 < coreAnchorConstant M Cb := by unfold coreAnchorConstant; positivity
  have hgap : 0 < coreAnchorGap M Cb Λ := by rw [coreAnchorGap_eq M Cb hΛp]; positivity
  rw [← coreFieldWeight_eq M Cb hΛp]
  unfold coreFieldWeight
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (M : ℝ) + 1)
  apply pow_le_pow_left₀ (by positivity) _ M
  apply div_le_div_of_nonneg_right _ hgap.le
  nlinarith [core_finite_frame_bound hΛ]

end Submission.Obl.k4_scalar_grid_cartesian_field
