import Mathlib

set_option maxRecDepth 10000

abbrev putnam_1983_a1_solution : ℕ := 2301
-- 2301

private def putnam_1983_a1_expValue (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * 5 ^ p.2

private def putnam_1983_a1_expSet : Finset (ℕ × ℕ) :=
  ((Finset.range 41).product (Finset.range 41)) ∪
  ((Finset.range 61).product (Finset.range 31))

private def putnam_1983_a1_divisorFinset : Finset ℤ :=
  putnam_1983_a1_expSet.image fun p => (putnam_1983_a1_expValue p : ℤ)

private lemma putnam_1983_a1_expValue_pos (p : ℕ × ℕ) :
    0 < putnam_1983_a1_expValue p := by
  dsimp [putnam_1983_a1_expValue]
  positivity

private lemma putnam_1983_a1_expValue_injective :
    Function.Injective putnam_1983_a1_expValue := by
  intro p q h
  have h2 := congrArg (fun n : ℕ => n.factorization 2) h
  have h5 := congrArg (fun n : ℕ => n.factorization 5) h
  dsimp [putnam_1983_a1_expValue] at h2 h5
  have h2' : p.1 = q.1 := by
    simpa [Nat.factorization_mul, Nat.Prime.factorization_pow,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)] using h2
  have h5' : p.2 = q.2 := by
    simpa [Nat.factorization_mul, Nat.Prime.factorization_pow,
      Nat.prime_five.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 2)] using h5
  exact Prod.ext h2' h5'

private lemma putnam_1983_a1_expValue_int_injective :
    Function.Injective fun p : ℕ × ℕ => (putnam_1983_a1_expValue p : ℤ) := by
  intro p q h
  exact putnam_1983_a1_expValue_injective (Int.ofNat.inj h)

private lemma putnam_1983_a1_expSet_mem_iff (p : ℕ × ℕ) :
    p ∈ putnam_1983_a1_expSet ↔
      (p.1 ≤ 40 ∧ p.2 ≤ 40) ∨ (p.1 ≤ 60 ∧ p.2 ≤ 30) := by
  simp [putnam_1983_a1_expSet]
  omega

private lemma putnam_1983_a1_divisor_exponents {m a b : ℕ}
    (h : m ∣ 2 ^ a * 5 ^ b) :
    ∃ p : ℕ × ℕ, p.1 ≤ a ∧ p.2 ≤ b ∧ m = 2 ^ p.1 * 5 ^ p.2 := by
  obtain ⟨u, v, hu, hv, hm⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 hv
  exact ⟨(i, j), hi, hj, hm⟩

private lemma putnam_1983_a1_of_dvd_ten (n : ℤ) (hn : n > 0)
    (hdiv : n ∣ (10 : ℤ) ^ 40) :
    ∃ p ∈ putnam_1983_a1_expSet, (putnam_1983_a1_expValue p : ℤ) = n := by
  have hcast : n ∣ (((10 : ℕ) ^ 40 : ℕ) : ℤ) := by simpa using hdiv
  have hnat0 : n.natAbs ∣ (10 : ℕ) ^ 40 := Int.dvd_natCast.mp hcast
  have h10 : (10 : ℕ) ^ 40 = 2 ^ 40 * 5 ^ 40 := by
    norm_num [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  have hnat : n.natAbs ∣ 2 ^ 40 * 5 ^ 40 := by rwa [h10] at hnat0
  obtain ⟨p, hp1, hp2, hpval⟩ := putnam_1983_a1_divisor_exponents hnat
  refine ⟨p, ?_, ?_⟩
  · rw [putnam_1983_a1_expSet_mem_iff]
    exact Or.inl ⟨hp1, hp2⟩
  · change ((2 ^ p.1 * 5 ^ p.2 : ℕ) : ℤ) = n
    rw [← hpval]
    exact Int.natAbs_of_nonneg hn.le

private lemma putnam_1983_a1_of_dvd_twenty (n : ℤ) (hn : n > 0)
    (hdiv : n ∣ (20 : ℤ) ^ 30) :
    ∃ p ∈ putnam_1983_a1_expSet, (putnam_1983_a1_expValue p : ℤ) = n := by
  have hcast : n ∣ (((20 : ℕ) ^ 30 : ℕ) : ℤ) := by simpa using hdiv
  have hnat0 : n.natAbs ∣ (20 : ℕ) ^ 30 := Int.dvd_natCast.mp hcast
  have h20 : (20 : ℕ) ^ 30 = 2 ^ 60 * 5 ^ 30 := by
    norm_num [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, mul_pow, pow_mul]
  have hnat : n.natAbs ∣ 2 ^ 60 * 5 ^ 30 := by rwa [h20] at hnat0
  obtain ⟨p, hp1, hp2, hpval⟩ := putnam_1983_a1_divisor_exponents hnat
  refine ⟨p, ?_, ?_⟩
  · rw [putnam_1983_a1_expSet_mem_iff]
    exact Or.inr ⟨hp1, hp2⟩
  · change ((2 ^ p.1 * 5 ^ p.2 : ℕ) : ℤ) = n
    rw [← hpval]
    exact Int.natAbs_of_nonneg hn.le

private lemma putnam_1983_a1_expValue_mem_target (p : ℕ × ℕ)
    (hp : p ∈ putnam_1983_a1_expSet) :
    (putnam_1983_a1_expValue p : ℤ) > 0 ∧
      ((putnam_1983_a1_expValue p : ℤ) ∣ (10 : ℤ) ^ 40 ∨
        (putnam_1983_a1_expValue p : ℤ) ∣ (20 : ℤ) ^ 30) := by
  have hmem := (putnam_1983_a1_expSet_mem_iff p).1 hp
  constructor
  · exact Int.natCast_pos.mpr (putnam_1983_a1_expValue_pos p)
  · rcases hmem with hA | hB
    · left
      have hnat : putnam_1983_a1_expValue p ∣ (10 : ℕ) ^ 40 := by
        have h10 : (10 : ℕ) ^ 40 = 2 ^ 40 * 5 ^ 40 := by
          norm_num [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
        rw [h10]
        dsimp [putnam_1983_a1_expValue]
        exact mul_dvd_mul (pow_dvd_pow 2 hA.1) (pow_dvd_pow 5 hA.2)
      have hcast : (putnam_1983_a1_expValue p : ℤ) ∣ (((10 : ℕ) ^ 40 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hnat
      simpa using hcast
    · right
      have hnat : putnam_1983_a1_expValue p ∣ (20 : ℕ) ^ 30 := by
        have h20 : (20 : ℕ) ^ 30 = 2 ^ 60 * 5 ^ 30 := by
          norm_num [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, mul_pow, pow_mul]
        rw [h20]
        dsimp [putnam_1983_a1_expValue]
        exact mul_dvd_mul (pow_dvd_pow 2 hB.1) (pow_dvd_pow 5 hB.2)
      have hcast : (putnam_1983_a1_expValue p : ℤ) ∣ (((20 : ℕ) ^ 30 : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hnat
      simpa using hcast

private lemma putnam_1983_a1_target_eq :
    {n : ℤ | n > 0 ∧ (n ∣ (10 : ℤ) ^ 40 ∨ n ∣ (20 : ℤ) ^ 30)} =
      (putnam_1983_a1_divisorFinset : Set ℤ) := by
  ext n
  constructor
  · rintro ⟨hnpos, hdiv | hdiv⟩
    · obtain ⟨p, hp, hpn⟩ := putnam_1983_a1_of_dvd_ten n hnpos hdiv
      rw [putnam_1983_a1_divisorFinset, Finset.mem_coe, Finset.mem_image]
      exact ⟨p, hp, hpn⟩
    · obtain ⟨p, hp, hpn⟩ := putnam_1983_a1_of_dvd_twenty n hnpos hdiv
      rw [putnam_1983_a1_divisorFinset, Finset.mem_coe, Finset.mem_image]
      exact ⟨p, hp, hpn⟩
  · intro hn
    rw [putnam_1983_a1_divisorFinset, Finset.mem_coe, Finset.mem_image] at hn
    obtain ⟨p, hp, rfl⟩ := hn
    exact putnam_1983_a1_expValue_mem_target p hp

private lemma putnam_1983_a1_expSet_card : putnam_1983_a1_expSet.card = 2301 := by
  native_decide

/--
How many positive integers $n$ are there such that $n$ is an exact divisor of at least one of the numbers $10^{40},20^{30}$?
-/
theorem putnam_1983_a1
: {n : ℤ | n > 0 ∧ (n ∣ 10 ^ 40 ∨ n ∣ 20 ^ 30)}.encard = putnam_1983_a1_solution :=
by
  rw [putnam_1983_a1_solution, putnam_1983_a1_target_eq]
  have hcard : putnam_1983_a1_divisorFinset.card = putnam_1983_a1_expSet.card := by
    rw [putnam_1983_a1_divisorFinset]
    exact Finset.card_image_of_injective _ putnam_1983_a1_expValue_int_injective
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, putnam_1983_a1_expSet_card]
