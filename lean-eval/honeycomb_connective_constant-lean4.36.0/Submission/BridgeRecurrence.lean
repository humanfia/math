import Mathlib

namespace Submission.BridgeRecurrence

open Filter Topology

noncomputable def harmonicConstant (k : ℝ) (bridge : ℕ → ℝ) : ℝ :=
  min (bridge 1) k⁻¹


theorem harmonicConstant_pos {k : ℝ} {bridge : ℕ → ℝ}
    (k_pos : 0 < k) (bridge_one_pos : 0 < bridge 1) :
    0 < harmonicConstant k bridge := by
  unfold harmonicConstant
  exact lt_min bridge_one_pos (inv_pos.mpr k_pos)


theorem harmonicConstant_le_bridge_one (k : ℝ) (bridge : ℕ → ℝ) :
    harmonicConstant k bridge ≤ bridge 1 :=
  min_le_left _ _


theorem mul_harmonicConstant_le_one {k : ℝ} (k_pos : 0 < k) (bridge : ℕ → ℝ) :
    k * harmonicConstant k bridge ≤ 1 := by
  have constant_le : harmonicConstant k bridge ≤ k⁻¹ := min_le_right _ _
  calc
    k * harmonicConstant k bridge ≤ k * k⁻¹ :=
      mul_le_mul_of_nonneg_left constant_le k_pos.le
    _ = 1 := mul_inv_cancel₀ k_pos.ne'


theorem harmonic_lower_bound {k : ℝ} {bridge : ℕ → ℝ}
    (k_pos : 0 < k) (bridge_nonneg : ∀ n, 0 ≤ bridge n)
    (bridge_one_pos : 0 < bridge 1)
    (recurrence : ∀ n : ℕ, 1 ≤ n →
      bridge n ≤ k * (bridge (n + 1)) ^ 2 + bridge (n + 1)) :
    ∀ n : ℕ, 1 ≤ n → harmonicConstant k bridge / n ≤ bridge n := by
  intro n n_pos
  induction n, n_pos using Nat.le_induction with
  | base =>
      simpa using harmonicConstant_le_bridge_one k bridge
  | succ n n_pos inductionHypothesis =>
      let constant := harmonicConstant k bridge
      have constant_pos : 0 < constant := harmonicConstant_pos k_pos bridge_one_pos
      have k_constant_le : k * constant ≤ 1 := mul_harmonicConstant_le_one k_pos bridge
      have n_real_pos : 0 < (n : ℝ) := by exact_mod_cast n_pos
      have succ_real_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      by_contra boundFails
      have next_lt : bridge (n + 1) < constant / (n + 1 : ℕ) := lt_of_not_ge boundFails
      have ratio_pos : 0 < constant / (n + 1 : ℕ) := div_pos constant_pos succ_real_pos
      have square_lt : (bridge (n + 1)) ^ 2 < (constant / (n + 1 : ℕ)) ^ 2 := by
        nlinarith [bridge_nonneg (n + 1)]
      have recurrence_upper :
          k * (bridge (n + 1)) ^ 2 + bridge (n + 1) <
            k * (constant / (n + 1 : ℕ)) ^ 2 + constant / (n + 1 : ℕ) := by
        nlinarith
      have fraction_upper :
          k * (constant / (n + 1 : ℕ)) ^ 2 + constant / (n + 1 : ℕ) ≤
            constant / n := by
        field_simp
        push_cast
        nlinarith [mul_nonneg k_pos.le constant_pos.le]
      have := recurrence n n_pos
      nlinarith


theorem not_summable_of_harmonic_lower_bound {bridge : ℕ → ℝ} {constant : ℝ}
    (constant_pos : 0 < constant) (bridge_nonneg : ∀ n, 0 ≤ bridge n)
    (lowerBound : ∀ n : ℕ, 1 ≤ n → constant / n ≤ bridge n) :
    ¬Summable bridge := by
  intro bridgeSummable
  have scaledHarmonicSummable : Summable (fun n : ℕ => constant * (1 / (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (f := bridge)
      (g := fun n : ℕ => constant * (1 / (n : ℝ))) ?_ ?_ bridgeSummable
    · intro n
      exact mul_nonneg constant_pos.le (by positivity)
    · intro n
      by_cases n_zero : n = 0
      · subst n
        simpa using bridge_nonneg 0
      · have n_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr n_zero
        simpa [div_eq_mul_inv] using lowerBound n n_pos
  have harmonicSummable := Summable.mul_left constant⁻¹ scaledHarmonicSummable
  apply Real.not_summable_one_div_natCast
  simpa [constant_pos.ne', mul_assoc] using harmonicSummable

end Submission.BridgeRecurrence
