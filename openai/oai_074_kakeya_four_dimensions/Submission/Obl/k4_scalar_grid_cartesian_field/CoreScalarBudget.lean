import Mathlib

namespace Submission.Obl.k4_scalar_grid_cartesian_field

/-- The fixed exponent in the original joint coefficient-bin list bound. -/
def coreListPower (M : ℕ) : ℕ := 3 * (M + 1) + M * (M + 1) ^ 2

noncomputable def coreListConstant (M : ℕ) (Cb : ℝ) : ℝ :=
  1024 ^ 3 + (Cb * ((1024 : ℝ) ^ 3) ^ coreListPower M) ^ 2 + 1

def coreListBudgetPower (M : ℕ) : ℕ := 2 * coreListPower M

noncomputable def coreListBudget (M : ℕ) (Cb Λ : ℝ) : ℝ :=
  coreListConstant M Cb * Λ ^ coreListBudgetPower M

/-- One monomial dominates the source value lists and both original row-polynomial lists. -/
theorem coreListBudget_bounds (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    1 ≤ coreListConstant M Cb ∧ 1 ≤ coreListBudget M Cb Λ ∧
      1024 ^ 3 * Λ ≤ coreListBudget M Cb Λ ∧
      (Cb * ((1024 : ℝ) ^ 3 * Λ) ^ coreListPower M) ^ 2 ≤ coreListBudget M Cb Λ := by
  have h₀ : 1 ≤ coreListConstant M Cb := by unfold coreListConstant; nlinarith [sq_nonneg (Cb * ((1024 : ℝ) ^ 3) ^ coreListPower M)]
  have hc : (1024 : ℝ) ^ 3 ≤ coreListConstant M Cb := by unfold coreListConstant; nlinarith [sq_nonneg (Cb * ((1024 : ℝ) ^ 3) ^ coreListPower M)]
  have hq : 1 ≤ coreListBudgetPower M := by unfold coreListBudgetPower coreListPower; omega
  have hpow : 1 ≤ Λ ^ coreListBudgetPower M := one_le_pow₀ hΛ
  have hΛpow : Λ ≤ Λ ^ coreListBudgetPower M := by simpa only [pow_one] using pow_le_pow_right₀ hΛ hq
  have hcoeff : (Cb * ((1024 : ℝ) ^ 3) ^ coreListPower M) ^ 2 ≤ coreListConstant M Cb := by
    unfold coreListConstant
    linarith
  refine ⟨h₀, one_le_mul_of_one_le_of_one_le h₀ hpow, ?_, ?_⟩
  · exact mul_le_mul hc hΛpow (by linarith) (by linarith)
  · have heq : (Cb * ((1024 : ℝ) ^ 3 * Λ) ^ coreListPower M) ^ 2 =
        (Cb * ((1024 : ℝ) ^ 3) ^ coreListPower M) ^ 2 * Λ ^ coreListBudgetPower M := by
      have hpoweq : (Λ ^ coreListPower M) ^ 2 = Λ ^ (2 * coreListPower M) := by
        rw [← pow_mul, Nat.mul_comm (coreListPower M) 2]
      unfold coreListBudgetPower
      rw [mul_pow ((1024 : ℝ) ^ 3) Λ (coreListPower M), ← hpoweq]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)

noncomputable def coreEtaConstant (M : ℕ) (Cb : ℝ) : ℝ :=
  16 * 729 * 361 * coreListConstant M Cb ^ 3

def coreEtaPower (M : ℕ) : ℕ := 2 + 3 + 6 + coreListBudgetPower M * 3

noncomputable def coreEta (M : ℕ) (Cb Λ : ℝ) : ℝ :=
  (1 / (4 * Λ ^ 2)) / (4 * (729 * Λ ^ 3) * (361 * Λ ^ 6) * coreListBudget M Cb Λ ^ 3)

/-- The original-mass Cartesian density is exactly inverse-polynomial in the common budget. -/
theorem coreEta_eq (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    coreEta M Cb Λ = 1 / (coreEtaConstant M Cb * Λ ^ coreEtaPower M) := by
  unfold coreEta coreEtaConstant coreEtaPower coreListBudget
  rw [mul_pow]
  simp only [pow_add, pow_mul]
  ring

noncomputable def coreAnchorConstant (M : ℕ) (Cb : ℝ) : ℝ :=
  56 * ((M : ℝ) + 2) ^ 2 * coreEtaConstant M Cb ^ ((M + 2) ^ 2)

def coreAnchorPower (M : ℕ) : ℕ := coreEtaPower M * (M + 2) ^ 2

noncomputable def coreAnchorGap (M : ℕ) (Cb Λ : ℝ) : ℝ :=
  coreEta M Cb Λ ^ ((M + 2) ^ 2) / (56 * ((M : ℝ) + 2) ^ 2)

/-- The chosen anchor gap is one reciprocal monomial, so one fixed smallness condition controls the mesh. -/
theorem coreAnchorGap_eq (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    coreAnchorGap M Cb Λ = 1 / (coreAnchorConstant M Cb * Λ ^ coreAnchorPower M) := by
  have hK₀ : 0 < coreListConstant M Cb := by unfold coreListConstant; positivity
  have hCη : 0 < coreEtaConstant M Cb := by unfold coreEtaConstant; positivity
  have hM : 0 < (M : ℝ) + 2 := by positivity
  unfold coreAnchorGap coreAnchorConstant coreAnchorPower
  rw [coreEta_eq M Cb hΛ, div_pow, mul_pow, one_pow, pow_mul]
  field_simp [hCη.ne', hM.ne', hΛ.ne']
  <;> ring

/-- No asymptotic choice is needed for the finite anchor mesh: the core's fixed smallness premise suffices. -/
theorem core_anchor_mesh_small (M : ℕ) (Cb : ℝ) {Λ ε ξ : ℝ} (hΛ : 1 ≤ Λ)
    (hξ : ξ ≤ ε) (hsmall : coreAnchorConstant M Cb * Λ ^ coreAnchorPower M * ε ≤ 1) :
    ξ ≤ coreAnchorGap M Cb Λ := by
  have hΛp : 0 < Λ := by linarith
  have hK₀ : 0 < coreListConstant M Cb := lt_of_lt_of_le zero_lt_one (coreListBudget_bounds M Cb hΛ).1
  have hC : 0 < coreAnchorConstant M Cb := by unfold coreAnchorConstant coreEtaConstant; positivity
  rw [coreAnchorGap_eq M Cb hΛp]
  apply hξ.trans
  apply (le_div_iff₀ (by positivity : 0 < coreAnchorConstant M Cb * Λ ^ coreAnchorPower M)).mpr
  simpa only [one_mul, mul_comm ε] using hsmall

/-- The regular-grid pencil bound fits the tensor sampler's collision budget. -/
theorem core_anchor_collision_budget (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ((M : ℝ) + 2) ^ 2 * (7 * coreAnchorGap M Cb Λ) +
      ((M : ℝ) + 2) ^ 2 * (7 * coreAnchorGap M Cb Λ) ≤
        coreEta M Cb Λ ^ ((M + 2) ^ 2) / 2 := by
  have hK₀ : 0 < coreListConstant M Cb := lt_of_lt_of_le zero_lt_one (coreListBudget_bounds M Cb hΛ).1
  have hη : 0 ≤ coreEta M Cb Λ := by unfold coreEta coreListBudget; positivity
  have heq : ((M : ℝ) + 2) ^ 2 * (7 * coreAnchorGap M Cb Λ) +
      ((M : ℝ) + 2) ^ 2 * (7 * coreAnchorGap M Cb Λ) =
      coreEta M Cb Λ ^ ((M + 2) ^ 2) / 4 := by
    unfold coreAnchorGap
    field_simp
    <;> ring
  rw [heq]
  nlinarith [pow_nonneg hη ((M + 2) ^ 2)]

noncomputable def coreSourceConstant (M : ℕ) (Cb : ℝ) : ℝ :=
  32 * coreListConstant M Cb ^ 3 * coreEtaConstant M Cb ^ ((M + 2) ^ 2)

def coreSourcePower (M : ℕ) : ℕ :=
  2 + coreListBudgetPower M * 3 + coreEtaPower M * (M + 2) ^ 2

noncomputable def coreSourceFraction (M : ℕ) (Cb Λ : ℝ) : ℝ :=
  ((1 / (4 * Λ ^ 2)) / (8 * coreListBudget M Cb Λ ^ 3)) * coreEta M Cb Λ ^ ((M + 2) ^ 2)

/-- The original relative success floor has one fixed reciprocal monomial. -/
theorem coreSourceFraction_eq (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    coreSourceFraction M Cb Λ = 1 / (coreSourceConstant M Cb * Λ ^ coreSourcePower M) := by
  have hK₀ : 0 < coreListConstant M Cb := by unfold coreListConstant; positivity
  have hCη : 0 < coreEtaConstant M Cb := by unfold coreEtaConstant; positivity
  unfold coreSourceFraction coreSourceConstant coreSourcePower coreListBudget
  rw [coreEta_eq M Cb hΛ]
  simp only [pow_add, pow_mul, mul_pow, div_pow, one_pow]
  field_simp [hK₀.ne', hCη.ne', hΛ.ne']
  <;> ring

/-- The original success fraction is positive and at most one. -/
theorem coreSourceFraction_bounds (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    1 ≤ coreSourceConstant M Cb ∧ 0 < coreSourceFraction M Cb Λ ∧ coreSourceFraction M Cb Λ ≤ 1 := by
  have hΛp : 0 < Λ := by linarith
  have hK₀ := (coreListBudget_bounds M Cb hΛ).1
  have hCη : 1 ≤ coreEtaConstant M Cb := by
    unfold coreEtaConstant
    have hKpow : 1 ≤ coreListConstant M Cb ^ 3 := one_le_pow₀ hK₀
    nlinarith
  have hC : 1 ≤ coreSourceConstant M Cb := by
    unfold coreSourceConstant
    have hKpow : 1 ≤ coreListConstant M Cb ^ 3 := one_le_pow₀ hK₀
    have hηpow : 1 ≤ coreEtaConstant M Cb ^ ((M + 2) ^ 2) := one_le_pow₀ hCη
    nlinarith
  rw [coreSourceFraction_eq M Cb hΛp]
  refine ⟨hC, by positivity, ?_⟩
  have hpower : 1 ≤ Λ ^ coreSourcePower M := one_le_pow₀ hΛ
  exact (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hC hpower)

noncomputable def coreFieldConstant (M : ℕ) (Cb : ℝ) : ℝ :=
  ((M : ℝ) + 1) * (32 * coreAnchorConstant M Cb) ^ M

def coreFieldPower (M : ℕ) : ℕ := (3 + coreAnchorPower M) * M

noncomputable def coreFieldWeight (M : ℕ) (Cb Λ : ℝ) : ℝ :=
  ((M : ℝ) + 1) * (2 * (16 * Λ ^ 3) / coreAnchorGap M Cb Λ) ^ M

/-- The tensor interpolation amplification is a single fixed monomial as well. -/
theorem coreFieldWeight_eq (M : ℕ) (Cb : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) :
    coreFieldWeight M Cb Λ = coreFieldConstant M Cb * Λ ^ coreFieldPower M := by
  have hK₀ : 0 < coreListConstant M Cb := by unfold coreListConstant; positivity
  have hCη : 0 < coreEtaConstant M Cb := by unfold coreEtaConstant; positivity
  have hCgap : 0 < coreAnchorConstant M Cb := by unfold coreAnchorConstant; positivity
  unfold coreFieldWeight coreFieldConstant coreFieldPower
  rw [coreAnchorGap_eq M Cb hΛ]
  have heq : 2 * (16 * Λ ^ 3) / (1 / (coreAnchorConstant M Cb * Λ ^ coreAnchorPower M)) =
      (32 * coreAnchorConstant M Cb) * Λ ^ (3 + coreAnchorPower M) := by
    rw [pow_add]
    field_simp
    <;> ring
  rw [heq, mul_pow, pow_mul]
  ring

/-- The explicit monomial also covers the enlarged row-table bound in the concrete core geometry. -/
theorem core_fiber_list_budget (M : ℕ) {Cb Λ : ℝ} (hCb : 0 ≤ Cb) (hΛ : 1 ≤ Λ) :
    (Cb * (max Λ (((4 * 141 + 11 : ℝ) ^ 3) * Λ + 2)) ^ coreListPower M) ^ 2 ≤
      coreListBudget M Cb Λ := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hbase : max Λ (((4 * 141 + 11 : ℝ) ^ 3) * Λ + 2) ≤ (1024 : ℝ) ^ 3 * Λ := by
    apply max_le <;> norm_num <;> nlinarith
  apply le_trans _ (coreListBudget_bounds M Cb hΛ).2.2.2
  apply pow_le_pow_left₀ (by positivity) _ 2
  apply mul_le_mul_of_nonneg_left _ hCb
  exact pow_le_pow_left₀ (le_trans hΛ0 (le_max_left _ _)) hbase _

end Submission.Obl.k4_scalar_grid_cartesian_field
