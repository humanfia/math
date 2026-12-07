import Submission.Helpers

open LeanEval.NumberTheory.VinogradovMeanValue

namespace Submission.VMVT

def solutionCount (s k X : ℕ) : ℕ :=
  Finset.card {(x, y) : (Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X) |
    ∀ j ≤ k, ∑ i, (x i).1 ^ j = ∑ i, (y i).1 ^ j}

theorem solutionCount_cast (s k X : ℕ) : (solutionCount s k X : ℝ) = J s k X := by
  rfl

theorem ambient_card (s X : ℕ) :
    Fintype.card ((Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X)) = X ^ (2 * s) := by
  simp [Fintype.card_prod, Nat.card_Icc, ← pow_add, two_mul]

theorem solutionCount_zero_moment (k X : ℕ) : solutionCount 0 k X = 1 := by
  simp [solutionCount]

theorem solutionCount_zero_degree (s X : ℕ) : solutionCount s 0 X = X ^ (2 * s) := by
  rw [solutionCount]
  simp only [Nat.le_zero, forall_eq]
  simp [← pow_add, two_mul]

theorem J_zero_moment (k X : ℕ) : J 0 k X = 1 := by
  rw [← solutionCount_cast, solutionCount_zero_moment]
  norm_num

theorem J_zero_degree (s X : ℕ) : J s 0 X = (X : ℝ) ^ (2 * s : ℕ) := by
  rw [← solutionCount_cast, solutionCount_zero_degree]
  norm_cast

theorem zero_moment_le_comparison (k X : ℕ) (ε : ℝ) (hε : 0 < ε) (hX : 1 ≤ X) :
    J 0 k X ≤ Submission.Helpers.comparison 0 k ε X := by
  rw [J_zero_moment]
  unfold Submission.Helpers.comparison
  norm_num only [Nat.cast_zero, zero_add, zero_mul]
  have hbase : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hfirst : (1 : ℝ) ≤ (X : ℝ) ^ ε := Real.one_le_rpow hbase hε.le
  exact hfirst.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))

theorem zero_degree_le_comparison (s X : ℕ) (ε : ℝ) (hε : 0 < ε) (hX : 1 ≤ X) :
    J s 0 X ≤ Submission.Helpers.comparison s 0 ε X := by
  rw [J_zero_degree]
  unfold Submission.Helpers.comparison
  norm_num only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
  have hbase : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hexponent : ((2 * s : ℕ) : ℝ) ≤ (2 * (s : ℝ)) + ε := by
    norm_num
    exact hε.le
  have hsecond := Real.rpow_le_rpow_of_exponent_le hbase hexponent
  rw [Real.rpow_natCast] at hsecond
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    hsecond.trans (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))

theorem quantitative_zero_moment (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J 0 k X ≤ C * Submission.Helpers.comparison 0 k ε X := by
  refine ⟨1, zero_le_one, ?_⟩
  intro X hX
  simpa using zero_moment_le_comparison k X ε hε hX

theorem quantitative_zero_degree (s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J s 0 X ≤ C * Submission.Helpers.comparison s 0 ε X := by
  refine ⟨1, zero_le_one, ?_⟩
  intro X hX
  simpa using zero_degree_le_comparison s X ε hε hX

def criticalIndex (k : ℕ) : ℕ :=
  k * (k + 1) / 2

theorem two_dvd_criticalNumerator (k : ℕ) : 2 ∣ k * (k + 1) := by
  exact even_iff_two_dvd.mp (Nat.even_mul_succ_self k)

theorem two_mul_criticalIndex (k : ℕ) : 2 * criticalIndex k = k * (k + 1) := by
  exact Nat.mul_div_cancel' (two_dvd_criticalNumerator k)

theorem criticalIndex_cast (k : ℕ) :
    (criticalIndex k : ℝ) = (k : ℝ) * (k + 1) / 2 := by
  rw [criticalIndex, Nat.cast_div (two_dvd_criticalNumerator k)]
  · norm_num
  · norm_num

theorem exists_prime_gt (k : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ k < p := by
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, hp, by omega⟩

end Submission.VMVT
