import Mathlib

open Topology Filter Polynomial Set

/--
Prove that there are unique positive integers $a$, $n$ such that $a^{n+1}-(a+1)^n=2001$.
-/
theorem putnam_2001_a5
: ∃! an : ℤ × ℕ, let (a, n) := an; a > 0 ∧ n > 0 ∧ a^(n+1) - (a+1)^n = 2001 := by
  refine ⟨(13, 2), ?_, ?_⟩
  · norm_num
  · intro an han
    rcases an with ⟨a, n⟩
    dsimp at han ⊢
    rcases han with ⟨ha_pos, hn_pos, hEq⟩
    have ha_dvd : a ∣ (2002 : ℤ) := by
      have hpow : a ^ (n + 1) ≡ 0 [ZMOD a] := by
        exact (dvd_pow_self a (by omega : n + 1 ≠ 0)).modEq_zero_int
      have hbase : a + 1 ≡ 1 [ZMOD a] := by
        rw [Int.modEq_iff_dvd]
        use -1
        ring
      have hone : (a + 1) ^ n ≡ 1 [ZMOD a] := by
        simpa using Int.ModEq.pow n hbase
      have hmod : a ^ (n + 1) - (a + 1) ^ n ≡ -1 [ZMOD a] := by
        simpa using hpow.sub hone
      have h2001 : (2001 : ℤ) ≡ -1 [ZMOD a] := by
        simpa [hEq] using hmod
      have hneg : a ∣ (-1 : ℤ) - 2001 := h2001.dvd
      norm_num at hneg
      exact hneg
    have ha_cases :
        a = 1 ∨ a = 2 ∨ a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 14 ∨ a = 22 ∨
          a = 26 ∨ a = 77 ∨ a = 91 ∨ a = 143 ∨ a = 154 ∨ a = 182 ∨
          a = 286 ∨ a = 1001 ∨ a = 2002 := by
      have hmem : a.natAbs ∈ Nat.divisors 2002 := by
        rw [Nat.mem_divisors]
        constructor
        · simpa [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr ha_dvd)
        · norm_num
      have hdivisors :
          Nat.divisors 2002 =
            ({1, 2, 7, 11, 13, 14, 22, 26, 77, 91, 143, 154, 182, 286,
              1001, 2002} : Finset ℕ) := by
        set_option maxRecDepth 10000 in
          decide
      rw [hdivisors] at hmem
      simp at hmem
      have ha_abs : (a.natAbs : ℤ) = a :=
        Int.natAbs_of_nonneg (le_of_lt ha_pos)
      omega
    have hmod_ap1_even (hn_even : Even n) :
        (2001 : ℤ) ≡ -1 [ZMOD a + 1] := by
      have hpow0 : (a + 1) ^ n ≡ 0 [ZMOD a + 1] := by
        exact (dvd_pow_self (a + 1) (by omega : n ≠ 0)).modEq_zero_int
      have hbase : a ≡ -1 [ZMOD a + 1] := by
        rw [Int.modEq_iff_dvd]
        use -1
        ring
      have hpowa : a ^ (n + 1) ≡ (-1 : ℤ) ^ (n + 1) [ZMOD a + 1] :=
        Int.ModEq.pow (n + 1) hbase
      have hn1_odd : Odd (n + 1) := hn_even.add_odd odd_one
      have hpowa' : a ^ (n + 1) ≡ -1 [ZMOD a + 1] := by
        simpa [hn1_odd.neg_one_pow] using hpowa
      have hmod : a ^ (n + 1) - (a + 1) ^ n ≡ -1 [ZMOD a + 1] := by
        simpa using hpowa'.sub hpow0
      simpa [hEq] using hmod
    have hmod_ap1_odd (hn_odd : Odd n) :
        (2001 : ℤ) ≡ 1 [ZMOD a + 1] := by
      have hpow0 : (a + 1) ^ n ≡ 0 [ZMOD a + 1] := by
        exact (dvd_pow_self (a + 1) (by omega : n ≠ 0)).modEq_zero_int
      have hbase : a ≡ -1 [ZMOD a + 1] := by
        rw [Int.modEq_iff_dvd]
        use -1
        ring
      have hpowa : a ^ (n + 1) ≡ (-1 : ℤ) ^ (n + 1) [ZMOD a + 1] :=
        Int.ModEq.pow (n + 1) hbase
      have hn1_even : Even (n + 1) := hn_odd.add_odd odd_one
      have hpowa' : a ^ (n + 1) ≡ 1 [ZMOD a + 1] := by
        simpa [hn1_even.neg_one_pow] using hpowa
      have hmod : a ^ (n + 1) - (a + 1) ^ n ≡ 1 [ZMOD a + 1] := by
        simpa using hpowa'.sub hpow0
      simpa [hEq] using hmod
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have hpos : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) n
      norm_num at hEq
      nlinarith
    · exfalso
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · have hm := hmod_ap1_even hn_even
        norm_num [Int.ModEq] at hm
      · have hm := hmod_ap1_odd hn_odd
        norm_num [Int.ModEq] at hm
    · exfalso
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · have hm := hmod_ap1_even hn_even
        norm_num [Int.ModEq] at hm
      · have h7 : (7 : ℤ) ≡ 1 [ZMOD 3] := by norm_num [Int.ModEq]
        have h8 : (8 : ℤ) ≡ -1 [ZMOD 3] := by norm_num [Int.ModEq]
        have h7p : (7 : ℤ) ^ (n + 1) ≡ 1 [ZMOD 3] := by
          simpa using Int.ModEq.pow (n + 1) h7
        have h8p : (8 : ℤ) ^ n ≡ -1 [ZMOD 3] := by
          simpa [hn_odd.neg_one_pow] using Int.ModEq.pow n h8
        have hmod : (7 : ℤ) ^ (n + 1) - (8 : ℤ) ^ n ≡ 2 [ZMOD 3] := by
          simpa using h7p.sub h8p
        have hEq7 : (7 : ℤ) ^ (n + 1) - (8 : ℤ) ^ n = 2001 := by
          simpa using hEq
        have h2001 : (2001 : ℤ) ≡ 2 [ZMOD 3] := by
          simpa [hEq7] using hmod
        norm_num [Int.ModEq] at h2001
    · exfalso
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · have hm := hmod_ap1_even hn_even
        norm_num [Int.ModEq] at hm
      · have hm := hmod_ap1_odd hn_odd
        norm_num [Int.ModEq] at hm
    · have hEq13 : (13 : ℤ) ^ (n + 1) - 14 ^ n = 2001 := by
        simpa using hEq
      have hn_even : Even n := by
        rcases Nat.even_or_odd n with hn_even | hn_odd
        · exact hn_even
        · exfalso
          have hm := hmod_ap1_odd hn_odd
          norm_num [Int.ModEq] at hm
      have hn_lt54 : n < 54 := by
        by_contra hnot
        have hnge : 54 ≤ n := by omega
        have hlt : (13 : ℤ) ^ (n + 1) < 14 ^ n := by
          let k := n - 54
          have hn_eq : n = 54 + k := by omega
          rw [hn_eq]
          have h_exp : 54 + k + 1 = 55 + k := by omega
          rw [h_exp, pow_add, pow_add]
          have hbase : (13 : ℤ) ^ 55 < 14 ^ 54 := by norm_num
          have hle_pow : (13 : ℤ) ^ k ≤ 14 ^ k := by
            exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
          have hpos13 : (0 : ℤ) < 13 ^ k := pow_pos (by norm_num) k
          have hpos14 : (0 : ℤ) ≤ 14 ^ 54 := by positivity
          have h1 : (13 : ℤ) ^ 55 * 13 ^ k < 14 ^ 54 * 13 ^ k := by
            exact mul_lt_mul_of_pos_right hbase hpos13
          have h2 : (14 : ℤ) ^ 54 * 13 ^ k ≤ 14 ^ 54 * 14 ^ k := by
            exact mul_le_mul_of_nonneg_left hle_pow hpos14
          exact lt_of_lt_of_le h1 h2
        nlinarith [hEq13]
      have h13mod : (13 : ℤ) ∣ (n : ℤ) - 2 := by
        have h14lin : ∀ n : ℕ, (14 : ℤ) ^ n ≡ 1 + 13 * (n : ℤ) [ZMOD 169] := by
          intro n
          induction n with
          | zero => norm_num [Int.ModEq]
          | succ n ih =>
              have hmul : (14 : ℤ) ^ n * 14 ≡
                  (1 + 13 * (n : ℤ)) * 14 [ZMOD 169] := ih.mul_right 14
              rw [← pow_succ] at hmul
              refine hmul.trans ?_
              rw [Int.modEq_iff_dvd]
              use -(n : ℤ)
              norm_num
              ring
        have h13zero : (13 : ℤ) ^ (n + 1) ≡ 0 [ZMOD 169] := by
          have h : (13 : ℤ) ^ 2 ∣ (13 : ℤ) ^ (n + 1) :=
            pow_dvd_pow (13 : ℤ) (by omega : 2 ≤ n + 1)
          norm_num at h
          exact h.modEq_zero_int
        have hmod : (13 : ℤ) ^ (n + 1) - 14 ^ n ≡
            -(1 + 13 * (n : ℤ)) [ZMOD 169] := by
          simpa using h13zero.sub (h14lin n)
        have h2001 : (2001 : ℤ) ≡ -(1 + 13 * (n : ℤ)) [ZMOD 169] := by
          simpa [hEq13] using hmod
        have hdiv169 : (169 : ℤ) ∣ 13 * ((n : ℤ) + 154) := by
          have hraw : (169 : ℤ) ∣ -(1 + 13 * (n : ℤ)) - 2001 := h2001.dvd
          have hneg : (169 : ℤ) ∣ - (-(1 + 13 * (n : ℤ)) - 2001) :=
            Int.dvd_neg.mpr hraw
          have heqraw :
              - (-(1 + 13 * (n : ℤ)) - 2001) = 13 * ((n : ℤ) + 154) := by
            ring
          rwa [heqraw] at hneg
        have hdiv' : (13 : ℤ) * 13 ∣ 13 * ((n : ℤ) + 154) := by
          simpa using hdiv169
        have h13 : (13 : ℤ) ∣ (n : ℤ) + 154 := by
          exact Int.dvd_of_mul_dvd_mul_left (by norm_num : (13 : ℤ) ≠ 0) hdiv'
        have h156 : (13 : ℤ) ∣ (156 : ℤ) := by norm_num
        have hsub : (13 : ℤ) ∣ ((n : ℤ) + 154) - 156 := Int.dvd_sub h13 h156
        have heq : ((n : ℤ) + 154) - 156 = (n : ℤ) - 2 := by omega
        rwa [heq] at hsub
      have hn_cases : n = 2 ∨ n = 28 := by
        rcases hn_even with ⟨r, hr⟩
        rcases h13mod with ⟨s, hs⟩
        omega
      rcases hn_cases with rfl | rfl
      · rfl
      · exfalso
        norm_num at hEq13
    all_goals
      exfalso
      rcases Nat.even_or_odd n with hn_even | hn_odd
      · have hm := hmod_ap1_even hn_even
        norm_num [Int.ModEq] at hm
      · have hm := hmod_ap1_odd hn_odd
        norm_num [Int.ModEq] at hm
