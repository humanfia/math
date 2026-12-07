import Mathlib

open Nat

-- 3
/--
For each positive integer $n$, let $k(n)$ be the number of ones in the binary representation of $2023 * n$. What is the minimum value of $k(n)$?
-/
theorem putnam_2023_b2
: sInf {(digits 2 (2023*n)).sum | n > 0} = ((3) : ℕ ) := by
  have digit_sum_eq_bitIndices_len : ∀ m : ℕ, (digits 2 m).sum = (bitIndices m).length := by
    intro m
    induction m using Nat.binaryRecFromOne with
    | zero => simp
    | one => simp
    | bit b n hn ih =>
        rw [Nat.digits_two_eq_bits, Nat.bits_append_bit _ _ (fun h0 => False.elim (hn h0))]
        cases b
        · simpa [Nat.bit_false_apply, Nat.bitIndices_two_mul, Nat.digits_two_eq_bits] using ih
        · rw [Nat.bit_true_apply]
          simp only [Nat.bitIndices_two_mul_add_one, List.map_cons, Bool.cond_true,
            List.sum_cons, List.length_cons, List.length_map]
          have ih' :
              (List.map (fun b => bif b then 1 else 0) n.bits).sum = n.bitIndices.length := by
            simpa [Nat.digits_two_eq_bits] using ih
          omega
  have two_pow_ne_zero_mod7 : ∀ a : ℕ, ((2 ^ a : ℕ) : ZMod 7) ≠ 0 := by
    intro a
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_eq_pow_mod a (by decide : (2 : ZMod 7) ^ 3 = 1)]
    have ha : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases a % 3 <;> decide
  have two_pow_add_ne_zero_mod7 : ∀ a b : ℕ, ((2 ^ a + 2 ^ b : ℕ) : ZMod 7) ≠ 0 := by
    intro a b
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_eq_pow_mod a (by decide : (2 : ZMod 7) ^ 3 = 1)]
    rw [pow_eq_pow_mod b (by decide : (2 : ZMod 7) ^ 3 = 1)]
    have ha : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hb : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases a % 3 <;> interval_cases b % 3 <;> decide
  have lower : ∀ n : ℕ, n > 0 → 3 ≤ (digits 2 (2023*n)).sum := by
    intro n hn
    let m : ℕ := 2023 * n
    have hmpos : 0 < m := by
      dsimp [m]
      exact Nat.mul_pos (by norm_num) hn
    have h7m : 7 ∣ m := by
      dsimp [m]
      exact dvd_mul_of_dvd_left (by norm_num : 7 ∣ 2023) n
    change 3 ≤ (digits 2 m).sum
    by_contra hlt
    have hle : (digits 2 m).sum ≤ 2 := by omega
    have hlen : m.bitIndices.length ≤ 2 := by
      rw [← digit_sum_eq_bitIndices_len m]
      exact hle
    have hne : m.bitIndices ≠ [] := by
      intro hnil
      have hzero : 0 = m := by
        simpa [hnil] using Nat.twoPowSum_bitIndices m
      omega
    cases hbi : m.bitIndices with
    | nil => exact (hne hbi).elim
    | cons a t =>
        cases t with
        | nil =>
            have hm_eq : 2^a = m := by
              simpa [hbi] using Nat.twoPowSum_bitIndices m
            have h7pow : 7 ∣ 2^a := by
              rw [hm_eq]
              exact h7m
            exact (two_pow_ne_zero_mod7 a) ((ZMod.natCast_eq_zero_iff (2^a) 7).2 h7pow)
        | cons b u =>
            cases u with
            | nil =>
                have hm_eq : 2^a + 2^b = m := by
                  simpa [hbi] using Nat.twoPowSum_bitIndices m
                have h7sum : 7 ∣ 2^a + 2^b := by
                  rw [hm_eq]
                  exact h7m
                exact (two_pow_add_ne_zero_mod7 a b)
                  ((ZMod.natCast_eq_zero_iff (2^a + 2^b) 7).2 h7sum)
            | cons c v =>
                have hbad : (a :: b :: c :: v).length ≤ 2 := by
                  simpa [hbi] using hlen
                simp at hbad
  have upper_mem : (3 : ℕ) ∈ {(digits 2 (2023*n)).sum | n > 0} := by
    refine ⟨74698827212965223383, ?_, ?_⟩
    · norm_num
    · let L : List ℕ := [1] ++ List.replicate 15 0 ++ [1] ++ List.replicate 60 0 ++ [1]
      have hL : L ∈ {L : List ℕ | L.length = 78 ∧ ∀ x ∈ L, x < 2} := by
        dsimp [L]
        norm_num
      have hOf : Nat.ofDigits 2 L = 2023 * 74698827212965223383 := by
        dsimp [L]
        simp [Nat.ofDigits_cons]
      calc
        (digits 2 (2023 * 74698827212965223383)).sum
            = (digits 2 (Nat.ofDigits 2 L)).sum := by rw [hOf]
        _ = L.sum := Nat.sum_digits_ofDigits_eq_sum (by norm_num) hL
        _ = 3 := by
          dsimp [L]
  apply le_antisymm
  · exact Nat.sInf_le upper_mem
  · exact le_csInf ⟨3, upper_mem⟩ (by
      intro y hy
      rcases hy with ⟨n, hn, rfl⟩
      exact lower n hn)
