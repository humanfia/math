import Mathlib

/--
Prove that, for any ten consecutive integers, at least one is relatively prime to all of the others.
-/
theorem putnam_1966_b2
(S : ℤ → Set ℤ)
(hS : S = fun n : ℤ => {n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8, n + 9})
: ∀ n : ℤ, n > 0 → (∃ k ∈ S n, ∀ m ∈ S n, k ≠ m → IsCoprime m k) := by
  subst S
  intro n _hn
  have hfinite : ∀ r : Fin 210, ∃ i : Fin 10, Nat.Coprime (r.1 + i.1) 210 := by
    set_option maxRecDepth 100000 in
    set_option maxHeartbeats 1000000 in
    decide
  obtain ⟨i, hi⟩ := hfinite ⟨(n : ZMod 210).val, ZMod.val_lt (n : ZMod 210)⟩
  let k : ℤ := n + (i : ℕ)
  have hc210 : IsCoprime k (210 : ℤ) := by
    have hunit : IsUnit ((((n : ZMod 210).val) + i.1 : ℕ) : ZMod 210) := by
      exact (ZMod.isUnit_iff_coprime (((n : ZMod 210).val) + i.1) 210).2 hi
    have hcast : ((((n : ZMod 210).val) + i.1 : ℕ) : ZMod 210) = (k : ZMod 210) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      norm_num [k]
    have hunit' : IsUnit (k : ZMod 210) := by
      rwa [hcast] at hunit
    exact (ZMod.coe_int_isUnit_iff_isCoprime k 210).mp hunit' |>.symm
  have hdiff : ∀ d : ℤ, -9 ≤ d → d ≤ 9 → d ≠ 0 → IsCoprime d k := by
    intro d hdlo hdhi hdne
    have h1 : IsCoprime (1 : ℤ) k := isCoprime_one_left
    have h2 : IsCoprime (2 : ℤ) k :=
      hc210.symm.of_isCoprime_of_dvd_left (by norm_num : (2 : ℤ) ∣ (210 : ℤ))
    have h3 : IsCoprime (3 : ℤ) k :=
      hc210.symm.of_isCoprime_of_dvd_left (by norm_num : (3 : ℤ) ∣ (210 : ℤ))
    have h5 : IsCoprime (5 : ℤ) k :=
      hc210.symm.of_isCoprime_of_dvd_left (by norm_num : (5 : ℤ) ∣ (210 : ℤ))
    have h6 : IsCoprime (6 : ℤ) k :=
      hc210.symm.of_isCoprime_of_dvd_left (by norm_num : (6 : ℤ) ∣ (210 : ℤ))
    have h7 : IsCoprime (7 : ℤ) k :=
      hc210.symm.of_isCoprime_of_dvd_left (by norm_num : (7 : ℤ) ∣ (210 : ℤ))
    have h4 : IsCoprime (4 : ℤ) k := by simpa using (h2.pow_left (m := 2))
    have h8 : IsCoprime (8 : ℤ) k := by simpa using (h2.pow_left (m := 3))
    have h9 : IsCoprime (9 : ℤ) k := by simpa using (h3.pow_left (m := 2))
    set_option maxRecDepth 100000 in
    interval_cases d
    · simpa using h9.neg_left
    · simpa using h8.neg_left
    · simpa using h7.neg_left
    · simpa using h6.neg_left
    · simpa using h5.neg_left
    · simpa using h4.neg_left
    · simpa using h3.neg_left
    · simpa using h2.neg_left
    · simpa using h1.neg_left
    · contradiction
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h7
    · simpa using h8
    · simpa using h9
  refine ⟨k, ?_, ?_⟩
  · fin_cases i <;> simp [k]
  · intro m hm hne
    have hmbounds : n ≤ m ∧ m ≤ n + 9 := by
      simp at hm
      omega
    have hibounds : 0 ≤ (((i : ℕ) : ℤ)) ∧ (((i : ℕ) : ℤ)) ≤ 9 := by
      constructor <;> omega
    have hdlo : -9 ≤ m - k := by
      omega
    have hdhi : m - k ≤ 9 := by
      omega
    have hdne : m - k ≠ 0 := by
      intro hz
      apply hne
      omega
    have hmk : IsCoprime (m - k) k := hdiff (m - k) hdlo hdhi hdne
    have hmk' := hmk.add_mul_right_left (1 : ℤ)
    simpa [k, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hmk'
