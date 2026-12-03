-- Adapted from LOT o060, session x0227, commit 8ab1402, CoefficientScales.lean.
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientBins

namespace Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients

/-- A logarithmic number of dyadic bins reaches any fixed polynomial cutoff;
its squared cardinality is absorbed by any prescribed positive power loss. -/
theorem exists_dyadic_cutoff_constant (P δ : ℝ) (hP : 0 ≤ P) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 2 ≤ lam →
      ∃ L : ℕ, 0 < L ∧ 1 / (2 : ℝ) ^ L ≤ lam ^ (-P) ∧
        ((L : ℝ) + 1) ^ 2 ≤ C * lam ^ δ := by
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := P / (Real.log 2 * ε) + 2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A ^ 2, sq_pos_of_pos hA, ?_⟩
  intro lam hlam
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near (Real.one_le_rpow hlam1 hP)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, by omega, ?_, ?_⟩
  · rw [one_div, Real.rpow_neg hlam0.le P]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlam0 _) hk₂.le
  · have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) k) hk₁
    rw [Real.log_pow, Real.log_rpow hlam0] at hlog
    have hk : (k : ℝ) ≤ (P / Real.log 2) * Real.log lam := by
      calc
        _ ≤ (P * Real.log lam) / Real.log 2 := (le_div_iff₀ hlog2).mpr hlog
        _ = _ := by ring
    have hg := Real.log_le_rpow_div hlam0.le hε
    have hpow1 : 1 ≤ lam ^ ε := Real.one_le_rpow hlam1 hε.le
    have hL : (k : ℝ) + 2 ≤ A * lam ^ ε := by
      calc
        _ ≤ (P / Real.log 2) * (lam ^ ε / ε) + 2 * lam ^ ε := by
          have h := mul_le_mul_of_nonneg_left hg (div_nonneg hP hlog2.le)
          linarith
        _ = _ := by dsimp [A]; ring
    have hp : (lam ^ ε) ^ 2 = lam ^ δ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
      congr 1
      dsimp [ε]
      ring
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 2) hL 2
    rw [mul_pow, hp] at hs
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hs

/-- The finite dyadic partition is relative to the coefficient norm, so its
number of levels is independent of the size of the input energy. -/
theorem exists_dyadic_partition {n : ℕ} (co : Fin n → ℂ) {top : ℝ}
    (htop : 0 < top) (hco : ∀ i, ‖co i‖ ≤ top) (L : ℕ) :
    ∃ tag : Fin n → Fin (L + 1),
      (∀ i, (tag i).val < L →
        top / (2 : ℝ) ^ ((tag i).val + 1) < ‖co i‖ ∧
          ‖co i‖ ≤ top / (2 : ℝ) ^ (tag i).val) ∧
      (∀ i, (tag i).val = L → ‖co i‖ ≤ top / (2 : ℝ) ^ L) := by
  classical
  have hex (i : Fin n) : ∃ k : ℕ, co i = 0 ∨
      (2 : ℝ) ^ k ≤ top / ‖co i‖ ∧ top / ‖co i‖ < (2 : ℝ) ^ (k + 1) := by
    by_cases hi : co i = 0
    · exact ⟨0, Or.inl hi⟩
    · have hnorm : 0 < ‖co i‖ := norm_pos_iff.mpr hi
      obtain ⟨k, hk⟩ := exists_nat_pow_near ((one_le_div hnorm).mpr (hco i))
        (by norm_num : (1 : ℝ) < 2)
      exact ⟨k, Or.inr hk⟩
  choose k hk using hex
  let tag : Fin n → Fin (L + 1) := fun i => if co i = 0 then ⟨L, by omega⟩
    else ⟨min (k i) L, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  refine ⟨tag, ?_, ?_⟩
  · intro i hi
    have hne : co i ≠ 0 := by
      intro hzero
      have hbad : L < L := by simpa only [tag, hzero, ite_eq_left, Fin.val_mk] using hi
      exact (lt_irrefl L) hbad
    have hmin : min (k i) L = (tag i).val := by simp only [tag, ite_eq_right hne, Fin.val_mk]
    have hkval : k i = (tag i).val := by omega
    have hb := (hk i).resolve_left hne
    rw [hkval] at hb
    have hnorm : 0 < ‖co i‖ := norm_pos_iff.mpr hne
    constructor
    · exact (div_lt_iff₀ (by positivity)).mpr (by
        simpa only [mul_comm] using (div_lt_iff₀ hnorm).mp hb.2)
    · exact (le_div_iff₀ (by positivity)).mpr (by
        simpa only [mul_comm] using (le_div_iff₀ hnorm).mp hb.1)
  · intro i hi
    by_cases hzero : co i = 0
    · simp only [hzero, norm_zero]
      positivity
    · have hmin : min (k i) L = L := by
        simpa only [tag, ite_eq_right hzero, Fin.val_mk] using hi
      have hLk : L ≤ k i := by omega
      have hnorm : 0 < ‖co i‖ := norm_pos_iff.mpr hzero
      have hb := (hk i).resolve_left hzero
      have hhi : ‖co i‖ ≤ top / (2 : ℝ) ^ (k i) := by
        exact (le_div_iff₀ (by positivity)).mpr (by
          simpa only [mul_comm] using (le_div_iff₀ hnorm).mp hb.1)
      exact hhi.trans (div_le_div_of_nonneg_left htop.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hLk))

end Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients
