import Submission.Obl.br3_rw_critical_endpoint.Config

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

/-- A strict halving improvement reaches every positive output loss in
finitely many steps, starting with the elementary exponent one. -/
theorem bound_all_of_bootstrap {s : ℝ}
    (hstep : ∀ a b : ℝ, 0 < a → a ≤ 1 → a / 2 < b → b < a →
      Bound s a → Bound s b) :
    ∀ α : ℝ, 0 < α → Bound s α := by
  have hgeom : ∀ n : ℕ, Bound s ((3 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simpa using bound_one s
    | succ n ih =>
      have hn : 0 < (3 / 4 : ℝ) ^ n := pow_pos (by norm_num) n
      apply hstep ((3 / 4 : ℝ) ^ n) ((3 / 4 : ℝ) ^ (n + 1)) hn
        (pow_le_one₀ (by norm_num) (by norm_num))
      · rw [pow_succ]
        linarith
      · rw [pow_succ]
        linarith
      · exact ih
  intro α hα
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hα (by norm_num : (3 / 4 : ℝ) < 1)
  exact (hgeom n).mono hn.le

end Submission.Obl.br3_rw_critical_endpoint.Boot
