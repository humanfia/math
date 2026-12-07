import Submission.Obl.Forrelation__tree_fourier_decay.Growth

namespace Submission.Obl.Forrelation__tree_fourier_decay

variable {n : ℕ}

/-- The squared Fourier bound leaves two powers of the denominator unused. -/
theorem budget_power_le {ell : ℕ} (hell : 0 < ell) {Q d E : ℝ}
    (hQ : 0 < Q) (hd : 0 ≤ d) (hbudget : d ≤ E / Q ^ 2) :
    Q ^ (2 * (ell - 1)) * d ^ ell ≤ E ^ ell / Q ^ 2 := by
  have hQ2 : 0 < Q ^ 2 := sq_pos_of_pos hQ
  have hdE : d * Q ^ 2 ≤ E := (le_div_iff₀ hQ2).mp hbudget
  apply (le_div_iff₀ hQ2).mpr
  calc
    Q ^ (2 * (ell - 1)) * d ^ ell * Q ^ 2 =
        (Q ^ (2 * (ell - 1)) * Q ^ 2) * d ^ ell := by ring
    _ = Q ^ (2 * ell) * d ^ ell := by
      rw [← pow_add, show 2 * (ell - 1) + 2 = 2 * ell by omega]
    _ = (d * Q ^ 2) ^ ell := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ E ^ ell := pow_le_pow_left₀ (mul_nonneg hd (sq_nonneg Q)) hdE ell

/-- Uniform specialization over a finite window of positive degrees. -/
theorem tree_level_sq_budget {q D ell M : ℕ} (hq : 0 < q) (hell : 0 < ell)
    (hellM : ell ≤ M) {A E c : ℝ} (hA : 1 ≤ A) (hE : 0 < E)
    (hn : (n : ℝ) ≤ A ^ q) (hbudget : (D : ℝ) ≤ E / (q : ℝ) ^ 2)
    (hnum : (4 * A) ^ M ≤ c ^ 2 * (q : ℝ) ^ 2)
    (T : QueryComplexity.DecisionTree n) (hT : T.depth ≤ D) :
    level (fun a => if T.eval a then 1 else 0) ell ^ 2 ≤ c ^ 2 * E ^ ell := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  by_cases hD : D = 0
  · have ht : T.depth = 0 := Nat.eq_zero_of_le_zero (hD ▸ hT)
    rw [level_eq_zero_of_depth_zero hell T ht]
    simp only [zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hg := tree_level_sq_bounded_dimension hq (Nat.pos_of_ne_zero hD) hell hA0 hn T hT
    have hb := budget_power_le hell hq0 (Nat.cast_nonneg D) hbudget
    have he : (4 * A) ^ ell ≤ (4 * A) ^ M :=
      pow_le_pow_right₀ (by linarith) hellM
    calc
      _ ≤ (4 * A) ^ ell * ((q : ℝ) ^ (2 * (ell - 1)) * (D : ℝ) ^ ell) := by
        simpa only [mul_assoc] using hg
      _ ≤ (4 * A) ^ ell * (E ^ ell / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ (4 * A) ^ M * (E ^ ell / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (c ^ 2 * (q : ℝ) ^ 2) * (E ^ ell / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = c ^ 2 * E ^ ell := by field_simp

theorem dimension_le_exponential (k t : ℕ) :
    (((k + 2) * 4 ^ t : ℕ) : ℝ) ≤ (4 * (k + 2 : ℝ)) ^ (t + 1) := by
  have hnat : (k + 2) * 4 ^ t ≤ (4 * (k + 2)) ^ (t + 1) := by
    calc
      (k + 2) * 4 ^ t ≤ (k + 2) ^ (t + 1) * 4 ^ (t + 1) :=
        Nat.mul_le_mul (Nat.le_pow (Nat.succ_pos t))
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
      _ = (4 * (k + 2)) ^ (t + 1) := by rw [mul_pow, mul_comm]
  exact_mod_cast hnat

theorem rpow_half_sq {m : ℝ} (hm : 0 ≤ m) (p : ℝ) (ell : ℕ) :
    (m ^ (p * (ell : ℝ) / 2)) ^ 2 = (m ^ p) ^ ell := by
  rw [← Real.rpow_mul_natCast hm _ 2, ← Real.rpow_mul_natCast hm p ell]
  congr 1
  push_cast
  ring

theorem exists_square_cutoff (C c : ℝ) (hc : 0 < c) :
    ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → C ≤ c ^ 2 * (t + 1 : ℝ) ^ 2 := by
  obtain ⟨t0, ht0⟩ := exists_nat_gt (C / c ^ 2)
  refine ⟨t0, fun t ht => ?_⟩
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hq1 : (1 : ℝ) ≤ (t + 1 : ℝ) := by exact_mod_cast Nat.succ_pos t
  have hqt0 : (t0 : ℝ) ≤ (t + 1 : ℝ) := by exact_mod_cast ht.trans (Nat.le_succ t)
  have hnum := (div_le_iff₀ hc2).mp (ht0.le.trans hqt0)
  calc
    C ≤ c ^ 2 * (t + 1 : ℝ) := by simpa [mul_comm] using hnum
    _ ≤ c ^ 2 * (t + 1 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc2.le

end Submission.Obl.Forrelation__tree_fourier_decay
