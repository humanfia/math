import ChallengeDeps

open QueryComplexity

/-- Theorem 1.1 (lower-bound half): for every `α < 4` there is no constant `C` with
`R(f) ≤ C · (1 + Q(f))^α` for all `n ≥ 1` and all total Boolean functions `f` on `n` bits.
Equivalently, `α_tot ≥ 4`. -/
theorem theorem_1_1_lower :
    ∀ α : ℝ, α < 4 → ∀ C : ℝ,
      ∃ (n : ℕ) (f : BoolFun n), 1 ≤ n ∧ C * (1 + (Q f : ℝ)) ^ α < (R f : ℝ) := by
  sorry
