import Mathlib

open Topology Filter

abbrev putnam_2019_a1_solution : Set ℤ :=
  {n : ℤ | n ≥ 0 ∧ ¬Int.ModEq 9 n 3 ∧ ¬Int.ModEq 9 n 6}

private lemma putnam_2019_a1_zmod9_ne_three :
    ∀ A B C : ZMod 9, A^3 + B^3 + C^3 - 3*A*B*C ≠ (3 : ZMod 9) := by
  native_decide

private lemma putnam_2019_a1_zmod9_ne_six :
    ∀ A B C : ZMod 9, A^3 + B^3 + C^3 - 3*A*B*C ≠ (6 : ZMod 9) := by
  native_decide

private lemma putnam_2019_a1_not_mod_three_or_six (A B C : ℤ) :
    ¬ Int.ModEq 9 (A^3 + B^3 + C^3 - 3*A*B*C) 3 ∧
    ¬ Int.ModEq 9 (A^3 + B^3 + C^3 - 3*A*B*C) 6 := by
  constructor
  · intro hbad
    have hz : ((A^3 + B^3 + C^3 - 3*A*B*C : ℤ) : ZMod 9) =
        ((3 : ℤ) : ZMod 9) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact hbad
    exact putnam_2019_a1_zmod9_ne_three (A : ZMod 9) (B : ZMod 9) (C : ZMod 9)
      (by simpa using hz)
  · intro hbad
    have hz : ((A^3 + B^3 + C^3 - 3*A*B*C : ℤ) : ZMod 9) =
        ((6 : ℤ) : ZMod 9) := by
      rw [ZMod.intCast_eq_intCast_iff]
      exact hbad
    exact putnam_2019_a1_zmod9_ne_six (A : ZMod 9) (B : ZMod 9) (C : ZMod 9)
      (by simpa using hz)

private lemma putnam_2019_a1_expr_nonneg {A B C : ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ A^3 + B^3 + C^3 - 3*A*B*C := by
  let Q : ℤ := A^2 + B^2 + C^2 - A*B - B*C - C*A
  have hsum : 0 ≤ A + B + C := by linarith
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (C - A)]
  have hfac : A^3 + B^3 + C^3 - 3*A*B*C = (A + B + C) * Q := by
    dsimp [Q]
    ring
  rw [hfac]
  exact mul_nonneg hsum hQ

private lemma putnam_2019_a1_rep_three_mul_add_one (t : ℤ) (ht : 0 ≤ t) :
    ∃ A B C : ℤ, A ≥ 0 ∧ B ≥ 0 ∧ C ≥ 0 ∧
      A^3 + B^3 + C^3 - 3*A*B*C = 3*t + 1 := by
  refine ⟨t + 1, t, t, by linarith, ht, ht, ?_⟩
  ring

private lemma putnam_2019_a1_rep_three_mul_add_two (t : ℤ) (ht : 0 ≤ t) :
    ∃ A B C : ℤ, A ≥ 0 ∧ B ≥ 0 ∧ C ≥ 0 ∧
      A^3 + B^3 + C^3 - 3*A*B*C = 3*t + 2 := by
  refine ⟨t, t + 1, t + 1, ht, by linarith, by linarith, ?_⟩
  ring

private lemma putnam_2019_a1_rep_nine_mul (t : ℤ) (ht : 1 ≤ t) :
    ∃ A B C : ℤ, A ≥ 0 ∧ B ≥ 0 ∧ C ≥ 0 ∧
      A^3 + B^3 + C^3 - 3*A*B*C = 9*t := by
  refine ⟨t + 1, t, t - 1, by linarith, by linarith, by linarith, ?_⟩
  ring

/--
Determine all possible values of the expression
\[
A^3+B^3+C^3-3ABC
\]
where $A, B$, and $C$ are nonnegative integers.
-/
theorem putnam_2019_a1
: {n : ℤ | ∃ A B C : ℤ, A ≥ 0 ∧ B ≥ 0 ∧ C ≥ 0 ∧ A^3 + B^3 + C^3 - 3*A*B*C = n} = putnam_2019_a1_solution :=
by
  ext n
  constructor
  · rintro ⟨A, B, C, hA, hB, hC, rfl⟩
    have hmods := putnam_2019_a1_not_mod_three_or_six A B C
    exact ⟨putnam_2019_a1_expr_nonneg hA hB hC, hmods.1, hmods.2⟩
  · intro hn
    rcases hn with ⟨hn0, hn3, hn6⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    have hdecomp : k = 9 * (k / 9) + k % 9 := by
      have := Nat.mod_add_div k 9
      omega
    have hlt : k % 9 < 9 := Nat.mod_lt k (by norm_num)
    interval_cases hmod : k % 9
    · by_cases hk : k = 0
      · subst k
        exact ⟨0, 0, 0, by norm_num⟩
      · have hq : 1 ≤ ((k / 9 : ℕ) : ℤ) := by
          have hkpos : 0 < k := Nat.pos_of_ne_zero hk
          omega
        rcases putnam_2019_a1_rep_nine_mul ((k / 9 : ℕ) : ℤ) hq with
          ⟨A, B, C, hA, hB, hC, hval⟩
        refine ⟨A, B, C, hA, hB, hC, ?_⟩
        rw [hval]
        omega
    · rcases putnam_2019_a1_rep_three_mul_add_one (3 * ((k / 9 : ℕ) : ℤ))
        (by positivity) with ⟨A, B, C, hA, hB, hC, hval⟩
      refine ⟨A, B, C, hA, hB, hC, ?_⟩
      rw [hval]
      omega
    · rcases putnam_2019_a1_rep_three_mul_add_two (3 * ((k / 9 : ℕ) : ℤ))
        (by positivity) with ⟨A, B, C, hA, hB, hC, hval⟩
      refine ⟨A, B, C, hA, hB, hC, ?_⟩
      rw [hval]
      omega
    · exfalso
      apply hn3
      rw [Int.modEq_iff_dvd]
      use -(((k / 9 : ℕ) : ℤ))
      omega
    · rcases putnam_2019_a1_rep_three_mul_add_one (3 * ((k / 9 : ℕ) : ℤ) + 1)
        (by positivity) with ⟨A, B, C, hA, hB, hC, hval⟩
      refine ⟨A, B, C, hA, hB, hC, ?_⟩
      rw [hval]
      omega
    · rcases putnam_2019_a1_rep_three_mul_add_two (3 * ((k / 9 : ℕ) : ℤ) + 1)
        (by positivity) with ⟨A, B, C, hA, hB, hC, hval⟩
      refine ⟨A, B, C, hA, hB, hC, ?_⟩
      rw [hval]
      omega
    · exfalso
      apply hn6
      rw [Int.modEq_iff_dvd]
      use -(((k / 9 : ℕ) : ℤ))
      omega
    · rcases putnam_2019_a1_rep_three_mul_add_one (3 * ((k / 9 : ℕ) : ℤ) + 2)
        (by positivity) with ⟨A, B, C, hA, hB, hC, hval⟩
      refine ⟨A, B, C, hA, hB, hC, ?_⟩
      rw [hval]
      omega
    · rcases putnam_2019_a1_rep_three_mul_add_two (3 * ((k / 9 : ℕ) : ℤ) + 2)
        (by positivity) with ⟨A, B, C, hA, hB, hC, hval⟩
      refine ⟨A, B, C, hA, hB, hC, ?_⟩
      rw [hval]
      omega
