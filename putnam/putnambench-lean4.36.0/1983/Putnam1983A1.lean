import Mathlib

-- 2301
/--
How many positive integers $n$ are there such that $n$ is an exact divisor of at least one of the numbers $10^{40},20^{30}$?
-/
theorem putnam_1983_a1
: {n : ℤ | n > 0 ∧ (n ∣ 10 ^ 40 ∨ n ∣ 20 ^ 30)}.encard = ((2301) : ℕ ) := by
  have h10_card : (Nat.divisors (10 ^ 40)).card = 1681 := by
    rw [Nat.card_divisors (by norm_num : (10 ^ 40 : ℕ) ≠ 0)]
    have hpf : Nat.primeFactors (10 ^ 40) = ({2, 5} : Finset ℕ) := by
      rw [Nat.primeFactors_pow]
      · rw [show (10 : ℕ) = 2 * 5 by norm_num]
        rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0)]
        ext x
        simp [Nat.Prime.primeFactors, Nat.prime_two, Nat.prime_five]
      · norm_num
    rw [hpf]
    rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 5)]
    have h2 : Nat.factorization (10 ^ 40) 2 = 40 := by
      rw [Nat.factorization_pow]
      rw [show (10 : ℕ) = 2 * 5 by norm_num]
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0)]
      simp [Nat.Prime.factorization, Nat.prime_two, Nat.prime_five]
    have h5 : Nat.factorization (10 ^ 40) 5 = 40 := by
      rw [Nat.factorization_pow]
      rw [show (10 : ℕ) = 2 * 5 by norm_num]
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0)]
      simp [Nat.Prime.factorization, Nat.prime_two, Nat.prime_five]
    rw [h2, h5]
    norm_num
  have h20_card : (Nat.divisors (20 ^ 30)).card = 1891 := by
    rw [Nat.card_divisors (by norm_num : (20 ^ 30 : ℕ) ≠ 0)]
    have hpf : Nat.primeFactors (20 ^ 30) = ({2, 5} : Finset ℕ) := by
      rw [Nat.primeFactors_pow]
      · rw [show (20 : ℕ) = 2 * (2 * 5) by norm_num]
        rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (2 * 5 : ℕ) ≠ 0)]
        rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0)]
        ext x
        simp [Nat.Prime.primeFactors, Nat.prime_two, Nat.prime_five]
      · norm_num
    rw [hpf]
    rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 5)]
    have h2 : Nat.factorization (20 ^ 30) 2 = 60 := by
      rw [Nat.factorization_pow]
      rw [show (20 : ℕ) = 2 * (2 * 5) by norm_num]
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (2 * 5 : ℕ) ≠ 0)]
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0)]
      simp [Nat.Prime.factorization, Nat.prime_two, Nat.prime_five]
    have h5 : Nat.factorization (20 ^ 30) 5 = 30 := by
      rw [Nat.factorization_pow]
      rw [show (20 : ℕ) = 2 * (2 * 5) by norm_num]
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (2 * 5 : ℕ) ≠ 0)]
      rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (by norm_num : (5 : ℕ) ≠ 0)]
      simp [Nat.Prime.factorization, Nat.prime_two, Nat.prime_five]
    rw [h2, h5]
    norm_num
  have hgcd_card : (Nat.divisors (Nat.gcd (10 ^ 40) (20 ^ 30))).card = 1271 := by
    rw [show Nat.gcd (10 ^ 40) (20 ^ 30) = (2 : ℕ) ^ 40 * 5 ^ 30 by norm_num]
    rw [Nat.card_divisors (by norm_num : ((2 : ℕ) ^ 40 * 5 ^ 30) ≠ 0)]
    have hpf : Nat.primeFactors ((2 : ℕ) ^ 40 * 5 ^ 30) = ({2, 5} : Finset ℕ) := by
      rw [Nat.primeFactors_mul (by norm_num : ((2 : ℕ) ^ 40) ≠ 0) (by norm_num : ((5 : ℕ) ^ 30) ≠ 0)]
      rw [Nat.primeFactors_pow, Nat.primeFactors_pow]
      · ext x
        simp [Nat.Prime.primeFactors, Nat.prime_two, Nat.prime_five]
      · norm_num
      · norm_num
    rw [hpf]
    rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 5)]
    have h2 : Nat.factorization ((2 : ℕ) ^ 40 * 5 ^ 30) 2 = 40 := by
      rw [Nat.factorization_mul (by norm_num : ((2 : ℕ) ^ 40) ≠ 0) (by norm_num : ((5 : ℕ) ^ 30) ≠ 0)]
      change Nat.factorization ((2 : ℕ) ^ 40) 2 + Nat.factorization ((5 : ℕ) ^ 30) 2 = 40
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      rw [Nat.Prime.factorization_pow Nat.prime_five]
      simp
    have h5 : Nat.factorization ((2 : ℕ) ^ 40 * 5 ^ 30) 5 = 30 := by
      rw [Nat.factorization_mul (by norm_num : ((2 : ℕ) ^ 40) ≠ 0) (by norm_num : ((5 : ℕ) ^ 30) ≠ 0)]
      change Nat.factorization ((2 : ℕ) ^ 40) 5 + Nat.factorization ((5 : ℕ) ^ 30) 5 = 30
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      rw [Nat.Prime.factorization_pow Nat.prime_five]
      simp
    rw [h2, h5]
    norm_num
  have hD_card : (Nat.divisors (10 ^ 40) ∪ Nat.divisors (20 ^ 30)).card = 2301 := by
    have hinter : Nat.divisors (10 ^ 40) ∩ Nat.divisors (20 ^ 30) =
        Nat.divisors (Nat.gcd (10 ^ 40) (20 ^ 30)) := by
      ext m
      simp only [Finset.mem_inter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hm10, _⟩, ⟨hm20, _⟩⟩
        exact ⟨Nat.dvd_gcd hm10 hm20, by norm_num⟩
      · rintro ⟨hmg, _⟩
        exact ⟨⟨hmg.trans (Nat.gcd_dvd_left _ _), by norm_num⟩,
          ⟨hmg.trans (Nat.gcd_dvd_right _ _), by norm_num⟩⟩
    have hsum := Finset.card_union_add_card_inter (Nat.divisors (10 ^ 40)) (Nat.divisors (20 ^ 30))
    rw [h10_card, h20_card, hinter, hgcd_card] at hsum
    generalize (Nat.divisors (10 ^ 40) ∪ Nat.divisors (20 ^ 30)).card = c at hsum ⊢
    omega
  have hset : {n : ℤ | n > 0 ∧ (n ∣ 10 ^ 40 ∨ n ∣ 20 ^ 30)} =
      (((Nat.divisors (10 ^ 40) ∪ Nat.divisors (20 ^ 30)).image fun m : ℕ => (m : ℤ)) : Set ℤ) := by
    ext z
    constructor
    · intro hz
      rcases hz with ⟨hzpos, hzdiv | hzdiv⟩
      · change z ∈ (Nat.divisors (10 ^ 40) ∪ Nat.divisors (20 ^ 30)).image (fun m : ℕ => (m : ℤ))
        rw [Finset.mem_image]
        refine ⟨z.toNat, ?_, ?_⟩
        · apply Finset.mem_union.mpr
          left
          rw [Nat.mem_divisors]
          constructor
          · rw [← Int.natCast_dvd_natCast]
            rw [Int.toNat_of_nonneg (le_of_lt hzpos)]
            simpa using hzdiv
          · norm_num
        · exact Int.toNat_of_nonneg (le_of_lt hzpos)
      · change z ∈ (Nat.divisors (10 ^ 40) ∪ Nat.divisors (20 ^ 30)).image (fun m : ℕ => (m : ℤ))
        rw [Finset.mem_image]
        refine ⟨z.toNat, ?_, ?_⟩
        · apply Finset.mem_union.mpr
          right
          rw [Nat.mem_divisors]
          constructor
          · rw [← Int.natCast_dvd_natCast]
            rw [Int.toNat_of_nonneg (le_of_lt hzpos)]
            simpa using hzdiv
          · norm_num
        · exact Int.toNat_of_nonneg (le_of_lt hzpos)
    · intro hz
      change z ∈ (Nat.divisors (10 ^ 40) ∪ Nat.divisors (20 ^ 30)).image (fun m : ℕ => (m : ℤ)) at hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨m, hm, rfl⟩
      rcases Finset.mem_union.mp hm with hm10 | hm20
      · have hmdvd : m ∣ (10 ^ 40 : ℕ) := (Nat.mem_divisors.mp hm10).1
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd (by positivity)
        constructor
        · exact_mod_cast hmpos
        · left
          change (m : ℤ) ∣ ((10 ^ 40 : ℕ) : ℤ)
          exact Int.natCast_dvd_natCast.mpr hmdvd
      · have hmdvd : m ∣ (20 ^ 30 : ℕ) := (Nat.mem_divisors.mp hm20).1
        have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmdvd (by positivity)
        constructor
        · exact_mod_cast hmpos
        · right
          change (m : ℤ) ∣ ((20 ^ 30 : ℕ) : ℤ)
          exact Int.natCast_dvd_natCast.mpr hmdvd
  rw [hset]
  rw [Set.encard_coe_eq_coe_finsetCard]
  rw [Finset.card_image_of_injective _ (show Function.Injective (fun m : ℕ => (m : ℤ)) from by
    intro a b h
    exact Int.ofNat_injective h)]
  rw [hD_card]
