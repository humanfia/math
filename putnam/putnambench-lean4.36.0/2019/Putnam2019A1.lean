import Mathlib

open Topology Filter

-- {n : ℤ | n ≥ 0 ∧ ¬Int.ModEq 9 n 3 ∧ ¬Int.ModEq 9 n 6}
/--
Determine all possible values of the expression
\[
A^3+B^3+C^3-3ABC
\]
where $A, B$, and $C$ are nonnegative integers.
-/
theorem putnam_2019_a1
: {n : ℤ | ∃ A B C : ℤ, A ≥ 0 ∧ B ≥ 0 ∧ C ≥ 0 ∧ A^3 + B^3 + C^3 - 3*A*B*C = n} = (({n : ℤ | n ≥ 0 ∧ ¬Int.ModEq 9 n 3 ∧ ¬Int.ModEq 9 n 6}) : Set ℤ ) := by
  ext n
  constructor
  · intro hn
    rcases hn with ⟨A, B, C, hA, hB, hC, rfl⟩
    constructor
    · let s : ℤ := A^2 + B^2 + C^2 - A*B - B*C - C*A
      have hs2 : 2 * s = (A - B)^2 + (B - C)^2 + (C - A)^2 := by
        dsimp [s]
        ring
      have hs2_nonneg : 0 ≤ 2 * s := by
        rw [hs2]
        nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
      have hs_nonneg : 0 ≤ s := by nlinarith
      have hsum_nonneg : 0 ≤ A + B + C := by linarith
      have hfactor : A^3 + B^3 + C^3 - 3*A*B*C = (A + B + C) * s := by
        dsimp [s]
        ring
      rw [hfactor]
      exact mul_nonneg hsum_nonneg hs_nonneg
    · constructor
      · have hnot3 : ∀ a b c : ZMod 9,
            a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ (3 : ZMod 9) := by
          decide
        intro h
        have hcast : ((A^3 + B^3 + C^3 - 3*A*B*C : ℤ) : ZMod 9) = (3 : ZMod 9) := by
          exact (ZMod.intCast_eq_intCast_iff (A^3 + B^3 + C^3 - 3*A*B*C) 3 9).2 h
        exact hnot3 (A : ZMod 9) (B : ZMod 9) (C : ZMod 9) (by
          simpa [Int.cast_pow] using hcast)
      · have hnot6 : ∀ a b c : ZMod 9,
            a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ (6 : ZMod 9) := by
          decide
        intro h
        have hcast : ((A^3 + B^3 + C^3 - 3*A*B*C : ℤ) : ZMod 9) = (6 : ZMod 9) := by
          exact (ZMod.intCast_eq_intCast_iff (A^3 + B^3 + C^3 - 3*A*B*C) 6 9).2 h
        exact hnot6 (A : ZMod 9) (B : ZMod 9) (C : ZMod 9) (by
          simpa [Int.cast_pow] using hcast)
  · rintro ⟨hn_nonneg, hn_not3, hn_not6⟩
    let k : ℤ := n / 9
    have hdecomp : n = 9 * k + n % 9 := by
      dsimp [k]
      exact (Int.mul_ediv_add_emod n 9).symm
    have hmod_nonneg : 0 ≤ n % 9 := by
      exact Int.emod_nonneg n (by norm_num)
    have hmod_lt : n % 9 < 9 := by
      exact Int.emod_lt_of_pos n (by norm_num)
    have hcases : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨
        n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
      omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · have hn_eq : n = 9 * k := by omega
      have hk_nonneg : 0 ≤ k := by omega
      by_cases hk_zero : k = 0
      · refine ⟨0, 0, 0, by norm_num, by norm_num, by norm_num, ?_⟩
        omega
      · have hk_pos : 1 ≤ k := by omega
        refine ⟨k + 1, k, k - 1, by omega, by omega, by omega, ?_⟩
        calc
          (k + 1)^3 + k^3 + (k - 1)^3 - 3*(k + 1)*k*(k - 1) = 9 * k := by ring
          _ = n := by omega
    · have hn_eq : n = 9 * k + 1 := by omega
      have hk_nonneg : 0 ≤ k := by omega
      refine ⟨3*k, 3*k, 3*k + 1, by omega, by omega, by omega, ?_⟩
      calc
        (3*k)^3 + (3*k)^3 + (3*k + 1)^3 - 3*(3*k)*(3*k)*(3*k + 1) = 9*k + 1 := by ring
        _ = n := by omega
    · have hn_eq : n = 9 * k + 2 := by omega
      have hk_nonneg : 0 ≤ k := by omega
      refine ⟨3*k + 1, 3*k + 1, 3*k, by omega, by omega, by omega, ?_⟩
      calc
        (3*k + 1)^3 + (3*k + 1)^3 + (3*k)^3 - 3*(3*k + 1)*(3*k + 1)*(3*k) = 9*k + 2 := by ring
        _ = n := by omega
    · exfalso
      exact hn_not3 (by
        unfold Int.ModEq
        rw [h3]
        norm_num)
    · have hn_eq : n = 9 * k + 4 := by omega
      have hk_nonneg : 0 ≤ k := by omega
      refine ⟨3*k + 1, 3*k + 1, 3*k + 2, by omega, by omega, by omega, ?_⟩
      calc
        (3*k + 1)^3 + (3*k + 1)^3 + (3*k + 2)^3 - 3*(3*k + 1)*(3*k + 1)*(3*k + 2) = 9*k + 4 := by ring
        _ = n := by omega
    · have hn_eq : n = 9 * k + 5 := by omega
      have hk_nonneg : 0 ≤ k := by omega
      refine ⟨3*k + 2, 3*k + 2, 3*k + 1, by omega, by omega, by omega, ?_⟩
      calc
        (3*k + 2)^3 + (3*k + 2)^3 + (3*k + 1)^3 - 3*(3*k + 2)*(3*k + 2)*(3*k + 1) = 9*k + 5 := by ring
        _ = n := by omega
    · exfalso
      exact hn_not6 (by
        unfold Int.ModEq
        rw [h6]
        norm_num)
    · have hn_eq : n = 9 * k + 7 := by omega
      have hk_nonneg : 0 ≤ k := by omega
      refine ⟨3*k + 2, 3*k + 2, 3*k + 3, by omega, by omega, by omega, ?_⟩
      calc
        (3*k + 2)^3 + (3*k + 2)^3 + (3*k + 3)^3 - 3*(3*k + 2)*(3*k + 2)*(3*k + 3) = 9*k + 7 := by ring
        _ = n := by omega
    · have hn_eq : n = 9 * k + 8 := by omega
      have hk_nonneg : 0 ≤ k := by omega
      refine ⟨3*k + 3, 3*k + 3, 3*k + 2, by omega, by omega, by omega, ?_⟩
      calc
        (3*k + 3)^3 + (3*k + 3)^3 + (3*k + 2)^3 - 3*(3*k + 3)*(3*k + 3)*(3*k + 2) = 9*k + 8 := by ring
        _ = n := by omega
