import Mathlib.NumberTheory.SiegelsLemma

namespace Submission.Roth

/-- Numerical data used throughout one fixed proof of Roth's theorem. -/
structure Parameters (degree : ℕ) (epsilon : ℝ) where
  delta : ℝ
  delta_pos : 0 < delta
  delta_le_epsilon : delta ≤ epsilon
  delta_le_half : delta ≤ 1 / 2
  two_lt_exponent : (2 : ℝ) < 2 + delta
  tolerance : ℝ
  tolerance_eq : tolerance = delta / 44
  tolerance_pos : 0 < tolerance
  twentyTwo_mul_tolerance_lt_delta : 22 * tolerance < delta
  arity : ℕ
  two_le_arity : 2 ≤ arity
  dimension_growth :
    (2 : ℝ) * degree < Real.exp (tolerance ^ 2 * arity / 16)
  eta : ℝ
  eta_eq : eta = tolerance / 4
  eta_pos : 0 < eta
  eta_lt_half : eta < 1 / 2

namespace Parameters

noncomputable def auxiliaryThreshold {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) : ℝ :=
  (parameters.arity : ℝ) / 2 * (1 - parameters.tolerance)

def transferThreshold {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) : ℝ :=
  parameters.tolerance * parameters.arity

noncomputable def dysonUpperThreshold {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) : ℝ :=
  parameters.tolerance * parameters.arity / 2

theorem tolerance_lt_one {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) : parameters.tolerance < 1 := by
  nlinarith [parameters.twentyTwo_mul_tolerance_lt_delta,
    parameters.delta_le_half]

theorem auxiliaryThreshold_pos {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    0 < auxiliaryThreshold parameters := by
  unfold auxiliaryThreshold
  have harity : (0 : ℝ) < parameters.arity := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) parameters.two_le_arity)
  exact mul_pos (div_pos harity (by norm_num))
    (sub_pos.mpr (tolerance_lt_one parameters))

theorem transferThreshold_lt_auxiliaryThreshold {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    transferThreshold parameters < auxiliaryThreshold parameters := by
  unfold transferThreshold auxiliaryThreshold
  have harity : (0 : ℝ) < parameters.arity := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) parameters.two_le_arity)
  have htolerance : parameters.tolerance < 1 / 44 := by
    nlinarith [parameters.twentyTwo_mul_tolerance_lt_delta,
      parameters.delta_le_half]
  nlinarith

theorem dysonUpperThreshold_lt_transferThreshold {degree : ℕ} {epsilon : ℝ}
    (parameters : Parameters degree epsilon) :
    dysonUpperThreshold parameters < transferThreshold parameters := by
  unfold dysonUpperThreshold transferThreshold
  have harity : (0 : ℝ) < parameters.arity := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) parameters.two_le_arity)
  nlinarith [parameters.tolerance_pos]

theorem exists_of_pos {degree : ℕ} {epsilon : ℝ} (h_epsilon : 0 < epsilon) :
    Nonempty (Parameters degree epsilon) := by
  let delta : ℝ := min epsilon (1 / 2)
  have h_delta_pos : 0 < delta := by
    simp only [delta, lt_min_iff]
    constructor
    · exact h_epsilon
    · norm_num
  have h_delta_epsilon : delta ≤ epsilon := min_le_left _ _
  have h_delta_half : delta ≤ 1 / 2 := min_le_right _ _
  let tolerance : ℝ := delta / 44
  have h_tolerance_pos : 0 < tolerance := by
    simp only [tolerance]
    positivity
  have h_tolerance_ne : tolerance ≠ 0 := ne_of_gt h_tolerance_pos
  obtain ⟨arity, h_arity⟩ :=
    exists_nat_gt (max (2 : ℝ)
      (((32 : ℝ) * degree + 1) / tolerance ^ 2))
  have h_two_lt_arity : (2 : ℝ) < arity :=
    (le_max_left _ _).trans_lt h_arity
  have h_two_le_arity : 2 ≤ arity := by
    exact_mod_cast h_two_lt_arity.le
  have h_bound : (((32 : ℝ) * degree + 1) / tolerance ^ 2) < arity :=
    (le_max_right _ _).trans_lt h_arity
  have h_scaled_bound :
      (32 : ℝ) * degree + 1 < tolerance ^ 2 * arity := by
    apply (div_lt_iff₀ (sq_pos_of_pos h_tolerance_pos)).mp at h_bound
    simpa [mul_comm] using h_bound
  have h_exponent_pos :
      0 < tolerance ^ 2 * (arity : ℝ) / 16 := by
    positivity
  have h_degree_lt_exponent :
      (2 : ℝ) * degree < tolerance ^ 2 * arity / 16 := by
    nlinarith
  have h_exp :
      (2 : ℝ) * degree < Real.exp (tolerance ^ 2 * arity / 16) := by
    have h_exp_lower := Real.add_one_lt_exp (ne_of_gt h_exponent_pos)
    linarith
  refine ⟨{
    delta := delta
    delta_pos := h_delta_pos
    delta_le_epsilon := h_delta_epsilon
    delta_le_half := h_delta_half
    two_lt_exponent := by linarith
    tolerance := tolerance
    tolerance_eq := rfl
    tolerance_pos := h_tolerance_pos
    twentyTwo_mul_tolerance_lt_delta := by
      simp only [tolerance]
      nlinarith
    arity := arity
    two_le_arity := h_two_le_arity
    dimension_growth := h_exp
    eta := tolerance / 4
    eta_eq := rfl
    eta_pos := by positivity
    eta_lt_half := by
      have h_tolerance_half : tolerance ≤ 1 / 88 := by
        simp only [tolerance]
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 44)).2
        nlinarith
      nlinarith
  }⟩

end Parameters

end Submission.Roth
