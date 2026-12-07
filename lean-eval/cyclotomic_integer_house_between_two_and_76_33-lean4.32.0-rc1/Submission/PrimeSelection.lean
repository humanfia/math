import Mathlib

namespace Submission.PrimeSelection

theorem conductor_cases (n : ℕ) :
    (∃ k : ℕ, n = 2 ^ k) ∨
      (∃ k : ℕ, n = 3 * 2 ^ k) ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ n = p * m ∧
        (p ≠ 3 ∨ p ∣ m) := by
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with htwo |
      ⟨p, hp, hpdiv, hpodd⟩
  · exact Or.inl htwo
  · obtain ⟨m, rfl⟩ := hpdiv
    by_cases hp_three : p = 3
    · subst p
      by_cases hthree_m : 3 ∣ m
      · exact Or.inr (Or.inr
          ⟨3, m, by norm_num, ⟨1, by norm_num⟩, rfl, Or.inr hthree_m⟩)
      · rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with hm_two |
          ⟨q, hq, hqdiv, hqodd⟩
        · obtain ⟨k, rfl⟩ := hm_two
          exact Or.inr (Or.inl ⟨k, rfl⟩)
        · obtain ⟨t, rfl⟩ := hqdiv
          exact Or.inr (Or.inr
            ⟨q, 3 * t, hq, hqodd, by ring, Or.inl (by
              intro hq_three
              subst q
              exact hthree_m ⟨t, rfl⟩)⟩)
    · exact Or.inr (Or.inr
        ⟨p, m, hp, hpodd, rfl, Or.inl hp_three⟩)

theorem refined_conductor_cases (n : ℕ) (hn : n ≠ 0) :
    (∃ k : ℕ, n = 2 ^ k) ∨
      (∃ k : ℕ, n = 3 * 2 ^ k) ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ n = p * m ∧
        (p ∣ m ∨
          (p ≠ 3 ∧ p.Coprime m ∧
            (∀ q : ℕ, q.Prime → Odd q → q ∣ m → q < p) ∧
            (∀ q : ℕ, q.Prime → Odd q → ¬q ^ 2 ∣ m))) := by
  by_cases hrepeated :
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ^ 2 ∣ n
  · obtain ⟨p, hp, hpodd, t, rfl⟩ := hrepeated
    exact Or.inr (Or.inr
      ⟨p, p * t, hp, hpodd, by ring, Or.inl (Nat.dvd_mul_right p t)⟩)
  · rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with htwo |
        ⟨r, hr, hrdiv, hrodd⟩
    · exact Or.inl htwo
    · let S : Finset ℕ := n.primeFactors.filter Odd
      have hS : S.Nonempty := by
        refine ⟨r, ?_⟩
        simp only [S, Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨⟨hr, hrdiv, hn⟩, hrodd⟩
      let p : ℕ := S.max' hS
      have hp_mem : p ∈ S := Finset.max'_mem S hS
      have hp_data : (p.Prime ∧ p ∣ n ∧ n ≠ 0) ∧ Odd p := by
        simpa only [S, Finset.mem_filter, Nat.mem_primeFactors] using hp_mem
      obtain ⟨⟨hp, hpdiv, -⟩, hpodd⟩ := hp_data
      obtain ⟨m, hnm⟩ := hpdiv
      have hpm : ¬p ∣ m := by
        intro hpdivm
        apply hrepeated
        refine ⟨p, hp, hpodd, ?_⟩
        obtain ⟨t, rfl⟩ := hpdivm
        rw [hnm]
        exact ⟨t, by simp [pow_two, mul_assoc]⟩
      have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
      have hlower :
          ∀ q : ℕ, q.Prime → Odd q → q ∣ m → q < p := by
        intro q hq hqodd hqdiv
        have hqdivn : q ∣ n := by
          rw [hnm]
          exact dvd_mul_of_dvd_right hqdiv p
        have hqmem : q ∈ S := by
          simp only [S, Finset.mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨hq, hqdivn, hn⟩, hqodd⟩
        have hqle : q ≤ p := Finset.le_max' S q hqmem
        have hqne : q ≠ p := by
          intro h
          subst q
          exact hpm hqdiv
        omega
      have hsquarefree :
          ∀ q : ℕ, q.Prime → Odd q → ¬q ^ 2 ∣ m := by
        intro q hq hqodd hqpow
        apply hrepeated
        refine ⟨q, hq, hqodd, ?_⟩
        rw [hnm]
        exact dvd_mul_of_dvd_right hqpow p
      by_cases hp_three : p = 3
      · rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with hm_two |
            ⟨q, hq, hqdiv, hqodd⟩
        · obtain ⟨k, hmk⟩ := hm_two
          exact Or.inr (Or.inl ⟨k, by rw [hnm, hmk, hp_three]⟩)
        · have hq_lt : q < 3 := by
            simpa only [hp_three] using hlower q hq hqodd hqdiv
          obtain ⟨t, ht⟩ := hqodd
          have hq_two := hq.two_le
          omega
      · exact Or.inr (Or.inr
          ⟨p, m, hp, hpodd, hnm,
            Or.inr ⟨hp_three, hcop, hlower, hsquarefree⟩⟩)

theorem eq_two_pow_or_three_mul_two_pow_of_odd_primes_lt_five
    (n : ℕ) (hn : n ≠ 0)
    (hlower : ∀ q : ℕ, q.Prime → Odd q → q ∣ n → q < 5)
    (hsquarefree : ∀ q : ℕ, q.Prime → Odd q → ¬q ^ 2 ∣ n) :
    (∃ k : ℕ, n = 2 ^ k) ∨ ∃ k : ℕ, n = 3 * 2 ^ k := by
  rcases refined_conductor_cases n hn with htwo | hthree | hodd
  · exact Or.inl htwo
  · exact Or.inr hthree
  · obtain ⟨q, t, hq, hqodd, hnt, huse⟩ := hodd
    rcases huse with hqt | ⟨hq_three, -, -, -⟩
    · exfalso
      apply hsquarefree q hq hqodd
      obtain ⟨u, rfl⟩ := hqt
      rw [hnt]
      exact ⟨u, by simp [pow_two, mul_assoc]⟩
    · have hq_lt : q < 5 := hlower q hq hqodd (by
        rw [hnt]
        exact q.dvd_mul_right t)
      obtain ⟨u, hu⟩ := hqodd
      have hq_two := hq.two_le
      omega

theorem small_seven_lower_conductor_cases
    (n : ℕ) (hn : n ≠ 0)
    (hlower : ∀ q : ℕ, q.Prime → Odd q → q ∣ n → q < 7)
    (hsquarefree : ∀ q : ℕ, q.Prime → Odd q → ¬q ^ 2 ∣ n) :
    (∃ k : ℕ, n = 2 ^ k) ∨
      (∃ k : ℕ, n = 3 * 2 ^ k) ∨
      (∃ k : ℕ, n = 5 * 2 ^ k) ∨
      ∃ k : ℕ, n = 15 * 2 ^ k := by
  rcases refined_conductor_cases n hn with htwo | hthree | hodd
  · exact Or.inl htwo
  · exact Or.inr (Or.inl hthree)
  · obtain ⟨q, t, hq, hqodd, hnt, huse⟩ := hodd
    rcases huse with hqt | ⟨hq_three, -, hsmall, hsquare⟩
    · exfalso
      apply hsquarefree q hq hqodd
      obtain ⟨u, rfl⟩ := hqt
      rw [hnt]
      exact ⟨u, by simp [pow_two, mul_assoc]⟩
    · have hq_lt : q < 7 := hlower q hq hqodd (by
        rw [hnt]
        exact q.dvd_mul_right t)
      have hq_five : q = 5 := by
        obtain ⟨u, hu⟩ := hqodd
        have hq_two := hq.two_le
        omega
      subst q
      have ht_ne : t ≠ 0 := by
        intro ht
        subst t
        apply hn
        simpa using hnt
      rcases eq_two_pow_or_three_mul_two_pow_of_odd_primes_lt_five
          t ht_ne hsmall hsquare with htwo | hthree
      · obtain ⟨k, rfl⟩ := htwo
        exact Or.inr (Or.inr (Or.inl ⟨k, hnt⟩))
      · obtain ⟨k, rfl⟩ := hthree
        exact Or.inr (Or.inr (Or.inr ⟨k, by rw [hnt]; ring⟩))

end Submission.PrimeSelection
