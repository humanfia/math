module

public import Poincare.Geometrization.Chapter04.RankIncrease

@[expose] public section

/-!
# GC blueprint, Chapter 4: the finite-rank numerical hierarchy

This file supplies the numerical constants used in AC28.  On the range
`1 ≤ k ≤ n + 1`, `finiteRankThreshold n k` is the printed constant
`200^(k-(n+1)) / (400*(n+1))`.  A natural exponent in the denominator
makes its positivity and the factor-200 recurrence explicit.
-/

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The threshold `τ_k` in AC28.  Its natural-subtraction extension to
indices above `n + 1` is constant. -/
def finiteRankThreshold (n k : ℕ) : ℝ :=
  1 / (400 * ((n : ℝ) + 1) * 200 ^ (n + 1 - k))

theorem finiteRankThreshold_pos (n k : ℕ) :
    0 < finiteRankThreshold n k := by
  unfold finiteRankThreshold
  positivity

/-- The denominator formula agrees with the printed integer-exponent
formula throughout the range used by AC28. -/
theorem finiteRankThreshold_eq_zpow {n k : ℕ} (hk : k ≤ n + 1) :
    finiteRankThreshold n k =
      (200 : ℝ) ^ ((k : ℤ) - ((n : ℤ) + 1)) /
        (400 * ((n : ℝ) + 1)) := by
  have hexp : (k : ℤ) - ((n : ℤ) + 1) = -((n + 1 - k : ℕ) : ℤ) := by
    omega
  rw [hexp, zpow_neg, zpow_natCast]
  unfold finiteRankThreshold
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]

/-- Consecutive thresholds differ by the factor `200`. -/
theorem finiteRankThreshold_succ {n k : ℕ} (hk : k ≤ n) :
    finiteRankThreshold n (k + 1) = 200 * finiteRankThreshold n k := by
  have hexp : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
  have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity : 0 < (n : ℝ) + 1)
  unfold finiteRankThreshold
  rw [hexp, pow_succ]
  field_simp [hn]

theorem finiteRankThreshold_mono {n k l : ℕ} (hkl : k ≤ l) :
    finiteRankThreshold n k ≤ finiteRankThreshold n l := by
  have hexp : n + 1 - l ≤ n + 1 - k := by omega
  have hpow : (200 : ℝ) ^ (n + 1 - l) ≤ 200 ^ (n + 1 - k) :=
    pow_le_pow_right₀ (by norm_num) hexp
  unfold finiteRankThreshold
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- Every threshold is no larger than the last threshold. -/
theorem finiteRankThreshold_le_top (n k : ℕ) :
    finiteRankThreshold n k ≤ 1 / (400 * ((n : ℝ) + 1)) := by
  have hpow : (1 : ℝ) ≤ 200 ^ (n + 1 - k) := one_le_pow₀ (by norm_num)
  unfold finiteRankThreshold
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hpow (show 0 ≤ 400 * ((n : ℝ) + 1) by positivity)

/-- The doubled threshold is small enough for the rank-`k` open-map
theorem, including at the terminal rank `n + 1`. -/
theorem finiteRankThreshold_two_mul_le {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    2 * finiteRankThreshold n k ≤ 1 / (100 * (k : ℝ)) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hknReal : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hkn
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  calc
    2 * finiteRankThreshold n k ≤ 2 * (1 / (400 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (finiteRankThreshold_le_top n k) (by norm_num)
    _ = 1 / (200 * ((n : ℝ) + 1)) := by
      field_simp
      norm_num
    _ ≤ 1 / (100 * (k : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith

/-- At a candidate rank `m ≤ n`, the next threshold satisfies the AC26
smallness hypothesis for `β`. -/
theorem finiteRankThreshold_succ_le_betaBound {n m : ℕ} (hmn : m ≤ n) :
    finiteRankThreshold n (m + 1) ≤ 1 / (200 * ((m : ℝ) + 1)) := by
  have hmnReal : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  apply (finiteRankThreshold_le_top n (m + 1)).trans
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The first threshold is a lower bound for every next-rank threshold.
This holds even outside the range needed by AC28. -/
theorem finiteRankThreshold_one_le_succ (n m : ℕ) :
    finiteRankThreshold n 1 ≤ finiteRankThreshold n (m + 1) := by
  exact finiteRankThreshold_mono (Nat.succ_le_succ (Nat.zero_le m))

/-- The error of the packet thickened to `2τ_m` is exactly `β / 100`
when `β = τ_(m+1)`. -/
theorem finiteRankThreshold_two_mul_eq_succ_div {n m : ℕ} (hmn : m ≤ n) :
    2 * finiteRankThreshold n m = finiteRankThreshold n (m + 1) / 100 := by
  rw [finiteRankThreshold_succ hmn]
  ring

/-- The single distortion constant in AC28. -/
def finiteRankDistortion (n : ℕ) : ℝ :=
  max (Real.sqrt n) ((100 * Real.pi / finiteRankThreshold n 1) ^ 2)

theorem finiteRankDistortion_pos (n : ℕ) : 0 < finiteRankDistortion n := by
  apply lt_of_lt_of_le (b := (100 * Real.pi / finiteRankThreshold n 1) ^ 2)
  · exact sq_pos_of_pos (div_pos (by positivity) (finiteRankThreshold_pos n 1))
  · exact le_max_right _ _

theorem finiteRankDistortion_one_le {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ finiteRankDistortion n := by
  apply le_trans (b := Real.sqrt n) ?_ (le_max_left _ _)
  have hnReal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnReal

/-- The upper coefficient of every rank-`m` chart with `m ≤ n` is
bounded by the common distortion. -/
theorem finiteRankDistortion_sqrt_le {m n : ℕ} (hmn : m ≤ n) :
    Real.sqrt m ≤ finiteRankDistortion n := by
  apply (Real.sqrt_le_sqrt ?_).trans (le_max_left _ _)
  exact_mod_cast hmn

/-- The inverse common distortion is below the AC26 lower coefficient
whenever `β` is at least the first threshold. -/
theorem finiteRankDistortion_inv_le_rankIncreaseEpsilon_of_threshold_le
    {n : ℕ} {β : ℝ} (hβ : finiteRankThreshold n 1 ≤ β) :
    (finiteRankDistortion n)⁻¹ ≤ rankIncreaseEpsilon β := by
  have hτpos := finiteRankThreshold_pos n 1
  have hfrac : 0 < finiteRankThreshold n 1 / (100 * Real.pi) := by positivity
  have hfracβ : finiteRankThreshold n 1 / (100 * Real.pi) ≤
      β / (100 * Real.pi) :=
    div_le_div_of_nonneg_right hβ (by positivity)
  have hε : rankIncreaseEpsilon (finiteRankThreshold n 1) ≤
      rankIncreaseEpsilon β := by
    unfold rankIncreaseEpsilon
    exact (sq_le_sq₀ hfrac.le (hfrac.le.trans hfracβ)).2 hfracβ
  apply le_trans (b := rankIncreaseEpsilon (finiteRankThreshold n 1)) ?_ hε
  apply (inv_le_iff_one_le_mul₀ (finiteRankDistortion_pos n)).2
  calc
    1 = rankIncreaseEpsilon (finiteRankThreshold n 1) *
        (100 * Real.pi / finiteRankThreshold n 1) ^ 2 := by
      unfold rankIncreaseEpsilon
      field_simp [ne_of_gt hτpos, Real.pi_ne_zero]
    _ ≤ rankIncreaseEpsilon (finiteRankThreshold n 1) *
        finiteRankDistortion n :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (rankIncreaseEpsilon_nonneg _)

/-- The lower coefficient needed at rank `m` dominates the inverse of
AC28's common distortion.  The denominator extension makes this valid
for every `m`, in particular for `1 ≤ m ≤ n`. -/
theorem finiteRankDistortion_inv_le_rankIncreaseEpsilon (n m : ℕ) :
    (finiteRankDistortion n)⁻¹ ≤ rankIncreaseEpsilon (finiteRankThreshold n (m + 1)) := by
  exact finiteRankDistortion_inv_le_rankIncreaseEpsilon_of_threshold_le
    (finiteRankThreshold_one_le_succ n m)

end

end Poincare.Geometrization.Chapter04
