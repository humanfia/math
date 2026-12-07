import Mathlib

-- Note: this problem admits several possible correct solutions; this is the one shown on the solutions document
-- 181
/--
Let $a_0=1$, $a_1=2$, and $a_n=4a_{n-1}-a_{n-2}$ for $n \geq 2$. Find an odd prime factor of $a_{2015}$.
-/
theorem putnam_2015_a2
(a : ℕ → ℤ)
(abase : a 0 = 1 ∧ a 1 = 2)
(arec : ∀ n ≥ 2, a n = 4 * a (n - 1) - a (n - 2))
: Odd ((181) : ℕ ) ∧ ((181) : ℕ ).Prime ∧ ((((181) : ℕ ) : ℤ) ∣ a 2015) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  let b : ℕ → ZMod 181 := fun n => (a n : ZMod 181)
  let c : ℕ → ZMod 181 :=
    fun n => (91 : ZMod 181) * ((35 : ZMod 181) ^ n + (150 : ZMod 181) ^ n)
  have h35sq : (35 : ZMod 181) ^ 2 = 4 * (35 : ZMod 181) - 1 := by
    decide
  have h150sq : (150 : ZMod 181) ^ 2 = 4 * (150 : ZMod 181) - 1 := by
    decide
  have hbc : ∀ n, b n = c n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
        dsimp [b, c]
        rw [abase.1]
        decide
    | one =>
        dsimp [b, c]
        rw [abase.2]
        decide
    | more n hn hn1 =>
        have hbrec : b (n + 2) = 4 * b (n + 1) - b n := by
          dsimp [b]
          rw [arec (n + 2) (by omega)]
          have hsub1 : n + 2 - 1 = n + 1 := by omega
          have hsub2 : n + 2 - 2 = n := by omega
          rw [hsub1, hsub2]
          norm_num
        have hcrec : c (n + 2) = 4 * c (n + 1) - c n := by
          dsimp [c]
          rw [show (35 : ZMod 181) ^ (n + 2) =
                (35 : ZMod 181) ^ n * (35 : ZMod 181) ^ 2 by
                rw [pow_add],
              show (150 : ZMod 181) ^ (n + 2) =
                (150 : ZMod 181) ^ n * (150 : ZMod 181) ^ 2 by
                rw [pow_add],
              show (35 : ZMod 181) ^ (n + 1) =
                (35 : ZMod 181) ^ n * (35 : ZMod 181) by
                rw [pow_succ],
              show (150 : ZMod 181) ^ (n + 1) =
                (150 : ZMod 181) ^ n * (150 : ZMod 181) by
                rw [pow_succ],
              h35sq, h150sq]
          ring
        rw [hbrec, hn, hn1, ← hcrec]
  have hb2015 : b 2015 = 0 := by
    rw [hbc]
    dsimp [c]
    have h35pow10 : (35 : ZMod 181) ^ 10 = -1 := by
      decide
    have h150pow10 : (150 : ZMod 181) ^ 10 = -1 := by
      decide
    have h35pow5 : (35 : ZMod 181) ^ 5 = 19 := by
      decide
    have h150pow5 : (150 : ZMod 181) ^ 5 = 162 := by
      decide
    rw [show (35 : ZMod 181) ^ 2015 =
          ((35 : ZMod 181) ^ 10) ^ 201 * (35 : ZMod 181) ^ 5 by
          rw [show 2015 = 10 * 201 + 5 by norm_num, pow_add, pow_mul],
        show (150 : ZMod 181) ^ 2015 =
          ((150 : ZMod 181) ^ 10) ^ 201 * (150 : ZMod 181) ^ 5 by
          rw [show 2015 = 10 * 201 + 5 by norm_num, pow_add, pow_mul],
        h35pow10, h150pow10, h35pow5, h150pow5]
    rw [show (-1 : ZMod 181) ^ 201 = -1 by norm_num]
    norm_num
    change ((16471 : ℕ) : ZMod 181) = ((0 : ℕ) : ZMod 181)
    rw [ZMod.natCast_eq_natCast_iff]
    norm_num [Nat.ModEq]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a 2015) 181).mp hb2015
