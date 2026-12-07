import Mathlib

open Topology Filter

lemma putnam_2017_b2_sum_formula (a : ℤ) : ∀ k : ℕ,
    2 * (∑ i ∈ Finset.range k, (a + i : ℤ)) = (k : ℤ) * (2 * a + k - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ]
      rw [mul_add, ih]
      ring

lemma putnam_2017_b2_odd_dvd {d : ℕ} (hodd : Odd d) (hd : d ∣ 2017 * 2^11) :
    d = 1 ∨ d = 2017 := by
  have hcop2 : Nat.Coprime d 2 := by
    simpa [Nat.coprime_two_right] using hodd
  have hcop : Nat.Coprime d (2^11) := by
    exact (Nat.coprime_pow_right_iff (by norm_num : 0 < 11) d 2).mpr hcop2
  have hd2017 : d ∣ 2017 := hcop.dvd_of_dvd_mul_right hd
  exact (Nat.dvd_prime (show Nat.Prime 2017 by norm_num)).mp hd2017

lemma putnam_2017_b2_unique_len {b : ℤ} {k : ℕ} (hb : b > 0) (hk : k > 1)
    (h : (k : ℤ) * (2 * b + k - 1) = 2017 * 2048) : k = 2017 := by
  have hkz_pos : (1 : ℤ) < k := by exact_mod_cast hk
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · let c : ℤ := 2 * b + k - 1
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      nlinarith
    have hc_cast : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_nonneg
    have hnat : k * c.toNat = 2017 * 2048 := by
      have hint : (k : ℤ) * (c.toNat : ℤ) = 2017 * 2048 := by
        rw [hc_cast]
        dsimp [c]
        norm_num at h ⊢
        exact h
      exact_mod_cast hint
    have hc_dvd : c.toNat ∣ 2017 * 2^11 := by
      refine ⟨k, ?_⟩
      norm_num
      rw [mul_comm]
      exact hnat.symm
    have hc_odd_int : Odd c := by
      dsimp [c]
      rcases hk_even with ⟨t, ht⟩
      subst k
      use b + t - 1
      simp
      ring
    have hc_odd_nat : Odd c.toNat := by
      rw [← Int.odd_coe_nat]
      simpa [hc_cast] using hc_odd_int
    rcases putnam_2017_b2_odd_dvd hc_odd_nat hc_dvd with hc1 | hc2017
    · have hc_eq_int : c = 1 := by
        rw [← hc_cast, hc1]
        norm_num
      dsimp [c] at hc_eq_int
      nlinarith
    · have hk2048 : k = 2048 := by
        rw [hc2017] at hnat
        omega
      have hc_eq_int : c = 2017 := by
        rw [← hc_cast, hc2017]
        norm_num
      dsimp [c] at hc_eq_int
      subst k
      norm_num at hc_eq_int
      nlinarith
  · have hk_dvd : k ∣ 2017 * 2^11 := by
      let c : ℤ := 2 * b + k - 1
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        nlinarith
      refine ⟨c.toNat, ?_⟩
      have hc_cast : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_nonneg
      have hint : (k : ℤ) * (c.toNat : ℤ) = 2017 * 2048 := by
        rw [hc_cast]
        dsimp [c]
        norm_num at h ⊢
        exact h
      have hnat : k * c.toNat = 2017 * 2048 := by
        exact_mod_cast hint
      norm_num
      exact hnat.symm
    rcases putnam_2017_b2_odd_dvd hk_odd hk_dvd with hk1 | hk2017
    · omega
    · exact hk2017

lemma putnam_2017_b2_alt_repr {p : ℤ → ℕ → Prop}
    (hp : ∀ N k, p N k ↔ ∃ a : ℤ, a > 0 ∧ (∑ i ∈ Finset.range k, (a + i : ℤ)) = N)
    (a b : ℤ) (k : ℕ) (hb : b > 0)
    (h : (k : ℤ) * (2 * b + k - 1) = 2017 * (2 * a + 2016)) :
    p (∑ i ∈ Finset.range 2017, (a + i : ℤ)) k := by
  rw [hp]
  refine ⟨b, hb, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
  rw [putnam_2017_b2_sum_formula, putnam_2017_b2_sum_formula]
  ring_nf at h ⊢
  exact h

abbrev putnam_2017_b2_solution : ℕ := 16
-- 16
/--
Suppose that a positive integer $N$ can be expressed as the sum of $k$ consecutive positive integers
\[
N = a + (a+1) +(a+2) + \cdots + (a+k-1)
\]
for $k=2017$ but for no other values of $k>1$. Considering all positive integers $N$ with this property, what is the smallest positive integer $a$ that occurs in any of these expressions?
-/
theorem putnam_2017_b2
  (S : ℤ → ℕ → ℤ)
  (p : ℤ → ℕ → Prop)
  (q : ℤ → Prop)
  (hS : S = fun (a : ℤ) k ↦ ∑ i ∈ Finset.range k, (a + i))
  (hp : ∀ N k, p N k ↔ ∃ a > 0, S a k = N)
  (hq : ∀ N, q N ↔ p N 2017 ∧ ∀ k : ℕ, k > 1 → k ≠ 2017 → ¬p N k) :
  IsLeast {a : ℤ | q (S a 2017)} putnam_2017_b2_solution :=
by
  subst S
  dsimp [putnam_2017_b2_solution]
  constructor
  · change q (∑ i ∈ Finset.range 2017, ((16 : ℤ) + i))
    rw [hq]
    constructor
    · rw [hp]
      exact ⟨16, by norm_num, rfl⟩
    · intro k hk1 hkne hp_alt
      rw [hp] at hp_alt
      rcases hp_alt with ⟨b, hbpos, hb_eq⟩
      have h2 : (k : ℤ) * (2 * b + k - 1) = 2017 * 2048 := by
        have hmul : 2 * (∑ i ∈ Finset.range k, (b + i : ℤ)) =
            2 * (∑ i ∈ Finset.range 2017, ((16 : ℤ) + i)) := by
          simpa using congrArg (fun x : ℤ => 2 * x) hb_eq
        rw [putnam_2017_b2_sum_formula, putnam_2017_b2_sum_formula] at hmul
        norm_num at hmul ⊢
        exact hmul
      exact hkne (putnam_2017_b2_unique_len hbpos hk1 h2)
  · intro a ha
    change q (∑ i ∈ Finset.range 2017, (a + i : ℤ)) at ha
    rw [hq] at ha
    rcases ha with ⟨hp2017, huniq⟩
    rw [hp] at hp2017
    rcases hp2017 with ⟨b, hbpos, hb_eq⟩
    have hba : b = a := by
      have hmul : 2 * (∑ i ∈ Finset.range 2017, (b + i : ℤ)) =
          2 * (∑ i ∈ Finset.range 2017, (a + i : ℤ)) := by
        simpa using congrArg (fun x : ℤ => 2 * x) hb_eq
      rw [putnam_2017_b2_sum_formula, putnam_2017_b2_sum_formula] at hmul
      norm_num at hmul
      nlinarith
    have ha_pos : a > 0 := by
      nlinarith
    by_contra hle
    have hlt : a < 16 := by omega
    have alt (a b : ℤ) (k : ℕ) (hb : b > 0)
        (h : (k : ℤ) * (2 * b + k - 1) = 2017 * (2 * a + 2016)) :
        p (∑ i ∈ Finset.range 2017, (a + i : ℤ)) k :=
      putnam_2017_b2_alt_repr hp a b k hb h
    interval_cases a
    · exact huniq 1009 (by norm_num) (by norm_num)
        (alt 1 1513 1009 (by norm_num) (by norm_num))
    · exact huniq 5 (by norm_num) (by norm_num)
        (alt 2 407432 5 (by norm_num) (by norm_num))
    · exact huniq 3 (by norm_num) (by norm_num)
        (alt 3 679728 3 (by norm_num) (by norm_num))
    · exact huniq 11 (by norm_num) (by norm_num)
        (alt 4 185559 11 (by norm_num) (by norm_num))
    · exact huniq 1013 (by norm_num) (by norm_num)
        (alt 5 1511 1013 (by norm_num) (by norm_num))
    · exact huniq 3 (by norm_num) (by norm_num)
        (alt 6 681745 3 (by norm_num) (by norm_num))
    · exact huniq 5 (by norm_num) (by norm_num)
        (alt 7 409449 5 (by norm_num) (by norm_num))
    · exact huniq 127 (by norm_num) (by norm_num)
        (alt 8 16073 127 (by norm_num) (by norm_num))
    · exact huniq 3 (by norm_num) (by norm_num)
        (alt 9 683762 3 (by norm_num) (by norm_num))
    · exact huniq 509 (by norm_num) (by norm_num)
        (alt 10 3780 509 (by norm_num) (by norm_num))
    · exact huniq 1019 (by norm_num) (by norm_num)
        (alt 11 1508 1019 (by norm_num) (by norm_num))
    · exact huniq 3 (by norm_num) (by norm_num)
        (alt 12 685779 3 (by norm_num) (by norm_num))
    · exact huniq 1021 (by norm_num) (by norm_num)
        (alt 13 1507 1021 (by norm_num) (by norm_num))
    · exact huniq 7 (by norm_num) (by norm_num)
        (alt 14 294479 7 (by norm_num) (by norm_num))
    · exact huniq 3 (by norm_num) (by norm_num)
        (alt 15 687796 3 (by norm_num) (by norm_num))
