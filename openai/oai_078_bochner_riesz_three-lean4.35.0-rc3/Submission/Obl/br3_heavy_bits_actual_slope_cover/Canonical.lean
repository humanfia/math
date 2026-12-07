import Mathlib

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

/-- A canonical crossing of a positive threshold occurs at only one coarse depth. -/
theorem canonical_depth_unique {δ Q : ℝ} (hδ : 0 < δ) (m l l' : ℕ)
    (hl : Q ≤ δ * (2 : ℝ) ^ (m * l))
    (hlprev : δ * (2 : ℝ) ^ (m * (l - 1)) < Q)
    (hl' : Q ≤ δ * (2 : ℝ) ^ (m * l'))
    (hl'prev : δ * (2 : ℝ) ^ (m * (l' - 1)) < Q) : l = l' := by
  have hle : ∀ u v : ℕ, u < v →
      δ * (2 : ℝ) ^ (m * u) ≤ δ * (2 : ℝ) ^ (m * (v - 1)) := by
    intro u v huv
    apply mul_le_mul_of_nonneg_left _ hδ.le
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.mul_le_mul_left m (by omega)
  rcases lt_trichotomy l l' with h | h | h
  · exact False.elim (not_lt_of_ge (hl.trans (hle l l' h)) hl'prev)
  · exact h
  · exact False.elim (not_lt_of_ge (hl'.trans (hle l' l h)) hlprev)

/-- The inverse root lies in a bounded interval at each fixed coarse block width. -/
theorem canonical_root_upper {δ Q : ℝ} (hδ1 : δ < 1) (hQ : 1 ≤ Q)
    (m l : ℕ) (hl : Q ≤ δ * (2 : ℝ) ^ (m * l))
    (hlprev : δ * (2 : ℝ) ^ (m * (l - 1)) < Q) :
    δ * (2 : ℝ) ^ (m * l) < Q * (2 : ℝ) ^ m := by
  have hl0 : 0 < l := by
    by_contra h
    have hz : l = 0 := by omega
    simp only [hz, mul_zero, pow_zero, mul_one] at hl
    linarith
  have he : m * l = m * (l - 1) + m := by
    calc
      _ = m * ((l - 1) + 1) := by congr 1; omega
      _ = _ := by ring
  rw [he, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hlprev (by positivity)

/-- A sufficiently small resolution forces a large inverse depth. -/
theorem inverse_depth_large {δ : ℝ} (hδ : 0 < δ) (n N : ℕ)
    (hsmall : δ < 1 / (2 : ℝ) ^ N) (hroot : 1 ≤ δ * (2 : ℝ) ^ n) : N < n := by
  by_contra h
  have hn : n ≤ N := by omega
  have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hn
  have hsmall' : δ * (2 : ℝ) ^ N < 1 := (lt_div_iff₀ (by positivity)).mp hsmall
  have h := mul_le_mul_of_nonneg_left hpow hδ.le
  linarith

/-- Any fixed geometric factor is absorbed by a positive linear depth budget. -/
theorem exists_depth_power_budget (h : ℝ) (hh : 0 < h) (M : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ (2 : ℝ) ^ (h * n) := by
  have hbase : 1 < (2 : ℝ) ^ h := Real.one_lt_rpow (by norm_num) hh
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M hbase
  refine ⟨N, ?_⟩
  intro n hn
  have he : ((2 : ℝ) ^ h) ^ N = (2 : ℝ) ^ (h * N) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [he] at hN
  apply hN.le.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hh.le

end Submission.Obl.br3_heavy_bits_actual_slope_cover
