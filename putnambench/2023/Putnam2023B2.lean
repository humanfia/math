import Mathlib

open Nat

private lemma putnam_2023_b2_digit_sum_bit (b : Bool) (n : ℕ) :
    (Nat.digits 2 (Nat.bit b n)).sum = b.toNat + (Nat.digits 2 n).sum := by
  cases b
  · by_cases hn : n = 0
    · subst n
      simp [Nat.bit]
    · simp [Nat.bit, Nat.digits_two_eq_bits, hn]
  · rw [Nat.digits_two_eq_bits, Nat.bits_append_bit n true (by intro; rfl),
      Nat.digits_two_eq_bits]
    simp

private lemma putnam_2023_b2_mod7_bit0_eq_zero {n : ℕ}
    (h : (Nat.bit false n) % 7 = 0) : n % 7 = 0 := by
  have h' : (2 * (n % 7)) % 7 = 0 := by
    simpa [Nat.bit, Nat.mul_mod] using h
  have hr : n % 7 < 7 := Nat.mod_lt _ (by norm_num)
  interval_cases hmod : n % 7 <;> simp at h'
  simp

private lemma putnam_2023_b2_mod7_bit0_residue {n : ℕ}
    (hres : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :
    (Nat.bit false n) % 7 = 0 ∨ (Nat.bit false n) % 7 = 1 ∨
      (Nat.bit false n) % 7 = 2 ∨ (Nat.bit false n) % 7 = 4 := by
  rcases hres with h | h | h | h <;> simp [Nat.bit, Nat.mul_mod, h]

private lemma putnam_2023_b2_mod7_bit1_ne_zero_of_residue {n : ℕ}
    (hres : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :
    (Nat.bit true n) % 7 ≠ 0 := by
  intro h
  have h' : (2 * (n % 7) + 1) % 7 = 0 := by
    simpa [Nat.bit, Nat.add_mod, Nat.mul_mod] using h
  rcases hres with hres | hres | hres | hres <;> omega

private lemma putnam_2023_b2_binary_digit_sum_mod_seven (n : ℕ) :
    (((Nat.digits 2 n).sum = 0 → n = 0) ∧
      ((Nat.digits 2 n).sum ≤ 1 →
        n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) ∧
      ((Nat.digits 2 n).sum ≤ 2 → n % 7 = 0 → n = 0)) := by
  induction n using Nat.binaryRec' with
  | zero =>
      constructor
      · intro
        rfl
      constructor
      · intro
        simp
      · intro _ _
        rfl
  | bit b n hb ih =>
      rcases ih with ⟨ih0, ih1, ih2⟩
      have hsum := putnam_2023_b2_digit_sum_bit b n
      cases b
      · constructor
        · intro hzero
          rw [hsum] at hzero
          simp at hzero
          have hnzero : (Nat.digits 2 n).sum = 0 := by omega
          simpa [Nat.bit] using congrArg (Nat.bit false) (ih0 hnzero)
        constructor
        · intro hle
          rw [hsum] at hle
          simp at hle
          have hnle : (Nat.digits 2 n).sum ≤ 1 := by omega
          exact putnam_2023_b2_mod7_bit0_residue (ih1 hnle)
        · intro hle hmod
          rw [hsum] at hle
          simp at hle
          have hnle : (Nat.digits 2 n).sum ≤ 2 := by omega
          have hnmod : n % 7 = 0 := putnam_2023_b2_mod7_bit0_eq_zero hmod
          simpa [Nat.bit] using congrArg (Nat.bit false) (ih2 hnle hnmod)
      · constructor
        · intro hzero
          rw [hsum] at hzero
          simp at hzero
        constructor
        · intro hle
          rw [hsum] at hle
          simp at hle
          have hnzero : (Nat.digits 2 n).sum = 0 := by omega
          have hn : n = 0 := ih0 hnzero
          subst n
          simp [Nat.bit]
        · intro hle hmod
          rw [hsum] at hle
          simp at hle
          have hnle : (Nat.digits 2 n).sum ≤ 1 := by omega
          exact False.elim (putnam_2023_b2_mod7_bit1_ne_zero_of_residue (ih1 hnle) hmod)

private lemma putnam_2023_b2_three_le_digit_sum_of_pos_dvd_seven {m : ℕ}
    (hm0 : m ≠ 0) (hm7 : 7 ∣ m) : 3 ≤ (Nat.digits 2 m).sum := by
  by_contra hlt
  have hle : (Nat.digits 2 m).sum ≤ 2 := by omega
  have hmod : m % 7 = 0 := Nat.mod_eq_zero_of_dvd hm7
  have hmzero : m = 0 := (putnam_2023_b2_binary_digit_sum_mod_seven m).2.2 hle hmod
  exact hm0 hmzero

abbrev putnam_2023_b2_solution : ℕ := 3
-- 3
/--
For each positive integer $n$, let $k(n)$ be the number of ones in the binary representation of $2023 * n$. What is the minimum value of $k(n)$?
-/
theorem putnam_2023_b2
: sInf {(digits 2 (2023*n)).sum | n > 0} = putnam_2023_b2_solution :=
by
  rw [putnam_2023_b2_solution]
  let S : Set ℕ := {(digits 2 (2023*n)).sum | n > 0}
  change sInf S = 3
  apply le_antisymm
  · have hw : (Nat.digits 2 (2023 * 74698827212965223383)).sum = 3 := by
      native_decide
    refine Nat.sInf_le ?_
    rw [← hw]
    exact ⟨74698827212965223383, by norm_num, rfl⟩
  · have hne : S.Nonempty := by
      refine ⟨(Nat.digits 2 (2023 * 1)).sum, ?_⟩
      exact ⟨1, by norm_num, rfl⟩
    refine le_csInf hne ?_
    rintro a ⟨n, hnpos, rfl⟩
    apply putnam_2023_b2_three_le_digit_sum_of_pos_dvd_seven
    · exact Nat.ne_of_gt (Nat.mul_pos (by norm_num) hnpos)
    · exact dvd_mul_of_dvd_left (by norm_num : 7 ∣ 2023) n
