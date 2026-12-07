import Mathlib

open scoped BigOperators

theorem choose_even_centralBinom_identity (n k : ℕ) (hk : k ≤ n) :
    ((2 * n).choose (2 * k) : ℝ) * (Nat.centralBinom k : ℝ) *
        (Nat.centralBinom (n - k) : ℝ) =
      (Nat.centralBinom n : ℝ) * (n.choose k : ℝ) ^ 2 := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (Nat.mul_le_mul_left 2 hk),
    Nat.cast_choose ℝ (by omega : k ≤ 2 * k),
    Nat.cast_choose ℝ (by omega : n - k ≤ 2 * (n - k)),
    Nat.cast_choose ℝ (by omega : n ≤ 2 * n),
    Nat.cast_choose ℝ hk]
  simp only [show 2 * n - 2 * k = 2 * (n - k) by omega,
    show 2 * k - k = k by omega,
    show 2 * (n - k) - (n - k) = n - k by omega,
    show 2 * n - n = n by omega]
  field_simp

noncomputable def w (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4 ^ n

theorem choose_even_w_identity (n k : ℕ) (hk : k ≤ n) :
    w k * w (n - k) * (2 * n).choose (2 * k) =
      w n * (n.choose k : ℝ) ^ 2 := by
  rw [w, w, w]
  have hpow : (4 : ℝ) ^ k * 4 ^ (n - k) = 4 ^ n := by
    rw [← pow_add]
    congr
    omega
  field_simp
  rw [hpow]
  calc
    (k.centralBinom : ℝ) * (n - k).centralBinom *
          ((2 * n).choose (2 * k) : ℝ) * 4 ^ n =
        (((2 * n).choose (2 * k) : ℝ) * k.centralBinom *
          (n - k).centralBinom) * 4 ^ n := by ring
    _ = ((n.centralBinom : ℝ) * (n.choose k : ℝ) ^ 2) * 4 ^ n := by
      rw [choose_even_centralBinom_identity n k hk]
    _ = 4 ^ n * (n.centralBinom : ℝ) * (n.choose k : ℝ) ^ 2 := by ring

#check Equiv.natSumNatEquivNat
#check Equiv.tsum_eq
#check Summable.sum
#check HasSum.sum
#check Equiv.hasSum_iff
#check Equiv.hasSum
