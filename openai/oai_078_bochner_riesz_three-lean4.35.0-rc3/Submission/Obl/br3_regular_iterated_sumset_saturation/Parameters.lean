import Mathlib

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

/-- A fixed additive entropy loss is an arbitrarily small fraction of one large
binary block. -/
theorem exists_block_length (e K : ℝ) (he : 0 < e) (m₀ : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m₀ ≤ m ∧ K ≤ e * m * Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (e * Real.log 2))
  let m := max (m₀ + 1) n
  have hmn : n ≤ m := Nat.le_max_right _ _
  have hmm₀ : m₀ + 1 ≤ m := Nat.le_max_left _ _
  refine ⟨m, by omega, by omega, ?_⟩
  have hlt : K / (e * Real.log 2) < m := hn.trans_le (by exact_mod_cast hmn)
  have hmul := (div_lt_iff₀ (mul_pos he hlog)).mp hlt
  nlinarith only [hmul]

/-- A sufficiently long tree absorbs the cost of its initial block. -/
theorem exists_depth_threshold (e : ℝ) (he : 0 < e) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → 1 ≤ e * l := by
  obtain ⟨l₀, hl₀⟩ := exists_nat_ge (1 / e)
  refine ⟨l₀, fun l hl => ?_⟩
  have hle : 1 / e ≤ l := hl₀.trans (by exact_mod_cast hl)
  simpa only [mul_comm] using (div_le_iff₀ he).mp hle

end Submission.Obl.br3_regular_iterated_sumset_saturation
