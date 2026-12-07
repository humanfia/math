import ChallengeDeps

open LeanEval.NumberTheory.VinogradovMeanValue

namespace Submission.Helpers

noncomputable def comparison (s k : ℕ) (ε : ℝ) (X : ℕ) : ℝ :=
  (X : ℝ) ^ ((s : ℝ) + ε) +
    (X : ℝ) ^ ((2 * s : ℝ) - (k : ℝ) * (k + 1) / 2 + ε)

theorem J_nonneg (s k X : ℕ) : 0 ≤ J s k X := by
  simp only [J, Nat.cast_nonneg]

theorem comparison_nonneg (s k : ℕ) (ε : ℝ) (X : ℕ) :
    0 ≤ comparison s k ε X := by
  unfold comparison
  positivity

theorem norm_le_of_pointwise_vmvt (s k : ℕ) (ε C : ℝ) (_hC : 0 ≤ C)
    (h : ∀ X : ℕ, 1 ≤ X → J s k X ≤ C * comparison s k ε X)
    (X : ℕ) (hX : 1 ≤ X) :
    ‖J s k X‖ ≤ C * ‖comparison s k ε X‖ := by
  simpa only [Real.norm_of_nonneg (J_nonneg s k X),
    Real.norm_of_nonneg (comparison_nonneg s k ε X)] using h X hX

theorem eventually_norm_le_vmvt (s k : ℕ) (ε C : ℝ) (hC : 0 ≤ C)
    (h : ∀ X : ℕ, 1 ≤ X → J s k X ≤ C * comparison s k ε X) :
    ∀ᶠ X in Filter.atTop, ‖J s k X‖ ≤ C * ‖comparison s k ε X‖ := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with X hX
  exact norm_le_of_pointwise_vmvt s k ε C hC h X hX

theorem isBigO_of_pointwise_vmvt (s k : ℕ) (ε : ℝ)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X → J s k X ≤ C * comparison s k ε X) :
    J s k =O[Filter.atTop] comparison s k ε := by
  obtain ⟨C, hC, hbound⟩ := h
  exact Asymptotics.IsBigO.of_bound C
    (eventually_norm_le_vmvt s k ε C hC hbound)

end Submission.Helpers
