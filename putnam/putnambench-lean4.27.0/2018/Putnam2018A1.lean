import Mathlib

private lemma putnam_2018_a1_prime_dvd_2018 {p : ℕ} (hp : p.Prime) (h : p ∣ 2018) :
    p = 2 ∨ p = 1009 := by
  have hmul : p ∣ 2 * 1009 := by
    norm_num [show 2018 = 2 * 1009 by norm_num] at h ⊢
    exact h
  rcases hp.dvd_mul.mp hmul with h2 | h1009
  · left
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  · right
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 1009)).mp h1009

private lemma putnam_2018_a1_prime_factorization_eq_zero_of_ne {p q : ℕ}
    (hq : q.Prime) (hpq : p ≠ q) :
    q.factorization p = 0 := by
  by_cases hpprime : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hpq ((Nat.prime_dvd_prime_iff_eq hpprime hq).mp h)
  · exact Nat.factorization_eq_zero_of_not_prime q hpprime

private lemma putnam_2018_a1_factorization_sq_eq_zero_of_ne {p : ℕ}
    (hp2 : p ≠ 2) (hp1009 : p ≠ 1009) :
    (4072324 : ℕ).factorization p = 0 := by
  by_contra hne
  have hpprime : p.Prime := by
    by_contra hnot
    exact hne (Nat.factorization_eq_zero_of_not_prime 4072324 hnot)
  have hpdvdN : p ∣ 2018 ^ 2 := by
    norm_num [show 2018 ^ 2 = (4072324 : ℕ) by norm_num]
    exact Nat.dvd_of_factorization_pos hne
  have hpdvd2018 : p ∣ 2018 := hpprime.dvd_of_dvd_pow hpdvdN
  rcases putnam_2018_a1_prime_dvd_2018 hpprime hpdvd2018 with rfl | rfl
  · exact hp2 rfl
  · exact hp1009 rfl

private lemma putnam_2018_a1_divisor_cases {n : ℕ} (hnpos : n ≠ 0)
    (hdiv : n ∣ 2018 ^ 2) :
    ∃ i j : ℕ, i ≤ 2 ∧ j ≤ 2 ∧ n = 2 ^ i * 1009 ^ j := by
  have hdiv' : n ∣ (4072324 : ℕ) := by
    norm_num [show 2018 ^ 2 = (4072324 : ℕ) by norm_num] at hdiv ⊢
    exact hdiv
  have hle : n.factorization ≤ (4072324 : ℕ).factorization :=
    (Nat.factorization_le_iff_dvd hnpos (by norm_num : (4072324 : ℕ) ≠ 0)).mpr hdiv'
  let i := n.factorization 2
  let j := n.factorization 1009
  have hfac2 : (4072324 : ℕ).factorization 2 = 2 := by native_decide
  have hfac1009 : (4072324 : ℕ).factorization 1009 = 2 := by native_decide
  have hi : i ≤ 2 := by
    dsimp [i]
    have h := hle 2
    rwa [hfac2] at h
  have hj : j ≤ 2 := by
    dsimp [j]
    have h := hle 1009
    rwa [hfac1009] at h
  refine ⟨i, j, hi, hj, ?_⟩
  apply Nat.eq_of_factorization_eq hnpos
    (mul_ne_zero (pow_ne_zero i (by norm_num)) (pow_ne_zero j (by norm_num)))
  intro p
  rw [Nat.factorization_mul (pow_ne_zero i (by norm_num)) (pow_ne_zero j (by norm_num))]
  simp only [Finsupp.coe_add, Pi.add_apply]
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two]
    rw [Nat.factorization_pow]
    simp [putnam_2018_a1_prime_factorization_eq_zero_of_ne (by norm_num : Nat.Prime 1009)
      (by norm_num : (2 : ℕ) ≠ 1009), i]
  · by_cases hp1009 : p = 1009
    · subst p
      rw [Nat.factorization_pow]
      rw [Nat.factorization_pow_self (by norm_num : Nat.Prime 1009)]
      simp [putnam_2018_a1_prime_factorization_eq_zero_of_ne Nat.prime_two
        (by norm_num : (1009 : ℕ) ≠ 2), j]
    · have hnp : n.factorization p = 0 := by
        have hlep := hle p
        have hzero := putnam_2018_a1_factorization_sq_eq_zero_of_ne hp2 hp1009
        omega
      rw [hnp]
      rw [Nat.factorization_pow, Nat.factorization_pow]
      simp [putnam_2018_a1_prime_factorization_eq_zero_of_ne Nat.prime_two hp2,
        putnam_2018_a1_prime_factorization_eq_zero_of_ne
          (by norm_num : Nat.Prime 1009) hp1009]

private lemma putnam_2018_a1_clear_denoms {a b : ℤ} (h : 0 < a ∧ 0 < b)
    (heq : (1 : ℚ) / a + (1 : ℚ) / b = (3 : ℚ) / 2018) :
    (2018 : ℤ) * (a + b) = 3 * a * b := by
  have ha0z : a ≠ 0 := by linarith
  have hb0z : b ≠ 0 := by linarith
  have ha0q : (a : ℚ) ≠ 0 := by exact_mod_cast ha0z
  have hb0q : (b : ℚ) ≠ 0 := by exact_mod_cast hb0z
  have hclearq : (2018 : ℚ) * ((a : ℚ) + (b : ℚ)) = 3 * (a : ℚ) * (b : ℚ) := by
    field_simp [ha0q, hb0q] at heq ⊢
    ring_nf at heq ⊢
    linarith
  norm_num at hclearq
  exact_mod_cast hclearq

abbrev putnam_2018_a1_solution : Set (ℤ × ℤ) :=
  {((673 : ℤ), (1358114 : ℤ)), ((674 : ℤ), (340033 : ℤ)),
    ((1009 : ℤ), (2018 : ℤ)), ((2018 : ℤ), (1009 : ℤ)),
    ((340033 : ℤ), (674 : ℤ)), ((1358114 : ℤ), (673 : ℤ))}
-- {⟨673, 1358114⟩, ⟨674, 340033⟩, ⟨1009, 2018⟩, ⟨2018, 1009⟩, ⟨340033, 674⟩, ⟨1358114, 673⟩}

private lemma putnam_2018_a1_mem_solution_of_eq {a b : ℤ} (h : 0 < a ∧ 0 < b)
    (heq : (1 : ℚ) / a + (1 : ℚ) / b = (3 : ℚ) / 2018) :
    ((a, b) ∈ putnam_2018_a1_solution) := by
  have hclearz : (2018 : ℤ) * (a + b) = 3 * a * b :=
    putnam_2018_a1_clear_denoms h heq
  have hprod : (3 * a - 2018) * (3 * b - 2018) = (2018 : ℤ) ^ 2 := by
    nlinarith
  have haposfactor : 0 < 3 * a - 2018 := by
    have hmul : (3 * a - 2018) * b = 2018 * a := by nlinarith
    have hmulpos : 0 < (3 * a - 2018) * b := by
      rw [hmul]
      nlinarith [h.1]
    exact pos_of_mul_pos_left hmulpos h.2.le
  have hbposfactor : 0 < 3 * b - 2018 := by
    have hmul : (3 * b - 2018) * a = 2018 * b := by nlinarith
    have hmulpos : 0 < (3 * b - 2018) * a := by
      rw [hmul]
      nlinarith [h.2]
    exact pos_of_mul_pos_left hmulpos h.1.le
  let x : ℕ := (3 * a - 2018).toNat
  let y : ℕ := (3 * b - 2018).toNat
  have hxcast : (x : ℤ) = 3 * a - 2018 := by
    dsimp [x]
    exact Int.toNat_of_nonneg haposfactor.le
  have hycast : (y : ℤ) = 3 * b - 2018 := by
    dsimp [y]
    exact Int.toNat_of_nonneg hbposfactor.le
  have hxne : x ≠ 0 := by
    intro hx0
    have : (x : ℤ) = 0 := by exact_mod_cast hx0
    linarith
  have hxy : x * y = 2018 ^ 2 := by
    have hxyZ : ((x * y : ℕ) : ℤ) = (2018 : ℤ) ^ 2 := by
      rw [Nat.cast_mul, hxcast, hycast, hprod]
    exact_mod_cast hxyZ
  have hdiv : x ∣ 2018 ^ 2 := ⟨y, hxy.symm⟩
  rcases putnam_2018_a1_divisor_cases hxne hdiv with ⟨i, j, hi, hj, hxcase⟩
  interval_cases i <;> interval_cases j <;> norm_num at hxcase
  all_goals
    norm_num [hxcase] at hxy hxcast hycast ⊢
    omega

/--
Find all ordered pairs $(a,b)$ of positive integers for which $\frac{1}{a} + \frac{1}{b} = \frac{3}{2018}$.
-/
theorem putnam_2018_a1
  (a b : ℤ)
  (h : 0 < a ∧ 0 < b) :
  ((1 : ℚ) / a + (1 : ℚ) / b = (3 : ℚ) / 2018) ↔ (⟨a, b⟩ ∈ putnam_2018_a1_solution) :=
by
  constructor
  · intro heq
    simpa [putnam_2018_a1_solution] using putnam_2018_a1_mem_solution_of_eq h heq
  · intro hmem
    norm_num [putnam_2018_a1_solution] at hmem ⊢
    rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem <;>
      rcases hmem with ⟨rfl, rfl⟩ <;> norm_num
