import Mathlib

open Set

abbrev putnam_1974_a3_solution : (Set ℕ) × (Set ℕ) :=
  ({p : ℕ | p.Prime ∧ p ≡ 1 [MOD 8]}, {p : ℕ | p.Prime ∧ p ≡ 5 [MOD 8]})
-- ({p : ℕ | p.Prime ∧ p ≡ 1 [MOD 8]}, {p : ℕ | p.Prime ∧ p ≡ 5 [MOD 8]})

lemma putnam_1974_a3_int_mod8_cases (z : ℤ) :
    z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
    z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by
  have hnonneg : 0 ≤ z % 8 := Int.emod_nonneg z (by norm_num : (8 : ℤ) ≠ 0)
  have hlt : z % 8 < 8 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 8)
  omega

lemma putnam_1974_a3_int_sq_mod8_cases (z : ℤ) :
    z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
  rcases putnam_1974_a3_int_mod8_cases z with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 <;>
    simp [pow_two, Int.mul_emod, *]

lemma putnam_1974_a3_four_mul_of_emod_four_eq_zero {z : ℤ} (hz : z % 4 = 0) :
    ∃ w : ℤ, z = 4 * w := by
  have hdiv : (4 : ℤ) ∣ z := (Int.dvd_iff_emod_eq_zero).mpr hz
  rcases hdiv with ⟨w, hw⟩
  exact ⟨w, by omega⟩

lemma putnam_1974_a3_two_mul_odd_of_emod_four_eq_two {z : ℤ} (hz : z % 4 = 2) :
    ∃ w : ℤ, z = 2 * w ∧ Odd w := by
  have hdiv2 : (2 : ℤ) ∣ z := by
    have hz2 : z % 2 = 0 := by
      rw [← Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 4), hz]
      norm_num
    exact (Int.dvd_iff_emod_eq_zero).mpr hz2
  rcases hdiv2 with ⟨w, hw⟩
  refine ⟨w, by omega, ?_⟩
  rw [Int.odd_iff]
  have hz4' : (2 * w) % 4 = 2 := by simpa [hw] using hz
  omega

lemma putnam_1974_a3_four_mul_of_sq_emod8_eq_zero {z : ℤ} (hzsq : z ^ 2 % 8 = 0) :
    ∃ w : ℤ, z = 4 * w := by
  rcases putnam_1974_a3_int_mod8_cases z with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · apply putnam_1974_a3_four_mul_of_emod_four_eq_zero
    rw [← Int.emod_emod_of_dvd z (by norm_num : (4 : ℤ) ∣ 8), h0]
    norm_num
  · simp [pow_two, Int.mul_emod, h1] at hzsq
  · simp [pow_two, Int.mul_emod, h2] at hzsq
  · simp [pow_two, Int.mul_emod, h3] at hzsq
  · apply putnam_1974_a3_four_mul_of_emod_four_eq_zero
    rw [← Int.emod_emod_of_dvd z (by norm_num : (4 : ℤ) ∣ 8), h4]
    norm_num
  · simp [pow_two, Int.mul_emod, h5] at hzsq
  · simp [pow_two, Int.mul_emod, h6] at hzsq
  · simp [pow_two, Int.mul_emod, h7] at hzsq

lemma putnam_1974_a3_two_mul_odd_of_sq_emod8_eq_four {z : ℤ} (hzsq : z ^ 2 % 8 = 4) :
    ∃ w : ℤ, z = 2 * w ∧ Odd w := by
  rcases putnam_1974_a3_int_mod8_cases z with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp [pow_two, Int.mul_emod, h0] at hzsq
  · simp [pow_two, Int.mul_emod, h1] at hzsq
  · apply putnam_1974_a3_two_mul_odd_of_emod_four_eq_two
    rw [← Int.emod_emod_of_dvd z (by norm_num : (4 : ℤ) ∣ 8), h2]
    norm_num
  · simp [pow_two, Int.mul_emod, h3] at hzsq
  · simp [pow_two, Int.mul_emod, h4] at hzsq
  · simp [pow_two, Int.mul_emod, h5] at hzsq
  · apply putnam_1974_a3_two_mul_odd_of_emod_four_eq_two
    rw [← Int.emod_emod_of_dvd z (by norm_num : (4 : ℤ) ∣ 8), h6]
    norm_num
  · simp [pow_two, Int.mul_emod, h7] at hzsq

lemma putnam_1974_a3_odd_of_sq_emod8_eq_one {z : ℤ} (hzsq : z ^ 2 % 8 = 1) :
    Odd z := by
  rcases putnam_1974_a3_int_mod8_cases z with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp [pow_two, Int.mul_emod, h0] at hzsq
  · rw [Int.odd_iff]
    rw [← Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 8), h1]
    norm_num
  · simp [pow_two, Int.mul_emod, h2] at hzsq
  · rw [Int.odd_iff]
    rw [← Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 8), h3]
    norm_num
  · simp [pow_two, Int.mul_emod, h4] at hzsq
  · rw [Int.odd_iff]
    rw [← Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 8), h5]
    norm_num
  · simp [pow_two, Int.mul_emod, h6] at hzsq
  · rw [Int.odd_iff]
    rw [← Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 8), h7]
    norm_num

lemma putnam_1974_a3_nat_mod8_eq_sq_mod8_of_sq_add_16sq {p : ℕ} {x y : ℤ}
    (h : (p : ℤ) = x ^ 2 + 16 * y ^ 2) : (p % 8 : ℤ) = x ^ 2 % 8 := by
  have hnat : ((p : ℤ) % 8) = (p % 8 : ℤ) := by
    simp
  rw [← hnat, h]
  calc
    (x ^ 2 + 16 * y ^ 2) % (8 : ℤ)
        = (x ^ 2 % 8 + (16 * y ^ 2) % 8) % 8 := by rw [Int.add_emod]
    _ = (x ^ 2 % 8 + 0) % 8 := by
      congr
      rw [show 16 * y ^ 2 = (8 : ℤ) * (2 * y ^ 2) by ring]
      exact Int.mul_emod_right 8 (2 * y ^ 2)
    _ = x ^ 2 % 8 := by simp

lemma putnam_1974_a3_mod8_one_of_prime_sq_add_16sq {p : ℕ} (hp : p.Prime)
    (hp2 : p > 2) {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 16 * y ^ 2) :
    p ≡ 1 [MOD 8] := by
  rw [Nat.ModEq]
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with htwo | hodd
    · omega
    · exact hodd
  have hpmod2 : p % 8 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8), hpodd]
  have hpmod_eq : (p % 8 : ℤ) = x ^ 2 % 8 :=
    putnam_1974_a3_nat_mod8_eq_sq_mod8_of_sq_add_16sq h
  rcases putnam_1974_a3_int_sq_mod8_cases x with hx | hx | hx
  · have hp0 : p % 8 = 0 := by exact_mod_cast hpmod_eq.trans hx
    omega
  · exact_mod_cast hpmod_eq.trans hx
  · have hp4 : p % 8 = 4 := by exact_mod_cast hpmod_eq.trans hx
    omega

lemma putnam_1974_a3_formB_mod8_cases (x y : ℤ) :
    (4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) % 8 = 0 ∨
    (4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) % 8 = 4 ∨
    (4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) % 8 = 5 := by
  rcases putnam_1974_a3_int_mod8_cases x with hx0 | hx1 | hx2 | hx3 | hx4 | hx5 | hx6 | hx7 <;>
  rcases putnam_1974_a3_int_mod8_cases y with hy0 | hy1 | hy2 | hy3 | hy4 | hy5 | hy6 | hy7 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, *]

lemma putnam_1974_a3_nat_mod8_eq_formB_mod8 {p : ℕ} {x y : ℤ}
    (h : (p : ℤ) = 4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) :
    (p % 8 : ℤ) = (4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) % 8 := by
  have hnat : ((p : ℤ) % 8) = (p % 8 : ℤ) := by
    simp
  rw [← hnat, h]

lemma putnam_1974_a3_mod8_five_of_prime_formB {p : ℕ} (hp : p.Prime)
    (hp2 : p > 2) {x y : ℤ}
    (h : (p : ℤ) = 4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) : p ≡ 5 [MOD 8] := by
  rw [Nat.ModEq]
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with htwo | hodd
    · omega
    · exact hodd
  have hpmod2 : p % 8 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by norm_num : 2 ∣ 8), hpodd]
  have hpmod_eq :
      (p % 8 : ℤ) = (4 * x ^ 2 + 4 * x * y + 5 * y ^ 2) % 8 :=
    putnam_1974_a3_nat_mod8_eq_formB_mod8 h
  rcases putnam_1974_a3_formB_mod8_cases x y with h0 | h4 | h5
  · have hp0 : p % 8 = 0 := by exact_mod_cast hpmod_eq.trans h0
    omega
  · have hp4 : p % 8 = 4 := by exact_mod_cast hpmod_eq.trans h4
    omega
  · exact_mod_cast hpmod_eq.trans h5

lemma putnam_1974_a3_nat_mod8_eq_sum_sq_mod8 {p : ℕ} {m n : ℤ}
    (h : (p : ℤ) = m ^ 2 + n ^ 2) : (p % 8 : ℤ) = (m ^ 2 + n ^ 2) % 8 := by
  have hnat : ((p : ℤ) % 8) = (p % 8 : ℤ) := by
    simp
  rw [← hnat, h]

lemma putnam_1974_a3_exists_formA_of_sum_sq_mod8_one {p : ℕ} {m n : ℤ}
    (hp8 : p ≡ 1 [MOD 8]) (h : (p : ℤ) = m ^ 2 + n ^ 2) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 16 * y ^ 2 := by
  have hp1_nat : p % 8 = 1 := by simpa [Nat.ModEq] using hp8
  have hp1_int : (p % 8 : ℤ) = 1 := by exact_mod_cast hp1_nat
  have hpmod_eq : (p % 8 : ℤ) = (m ^ 2 + n ^ 2) % 8 :=
    putnam_1974_a3_nat_mod8_eq_sum_sq_mod8 h
  have hsumtarget : (m ^ 2 + n ^ 2) % 8 = 1 := hpmod_eq ▸ hp1_int
  have hsum_mod : (m ^ 2 + n ^ 2) % 8 = (m ^ 2 % 8 + n ^ 2 % 8) % 8 := by
    rw [Int.add_emod]
  rcases putnam_1974_a3_int_sq_mod8_cases m with hm0 | hm1 | hm4
  · rcases putnam_1974_a3_int_sq_mod8_cases n with hn0 | hn1 | hn4
    · rw [hsum_mod, hm0, hn0] at hsumtarget; norm_num at hsumtarget
    · rcases putnam_1974_a3_four_mul_of_sq_emod8_eq_zero hm0 with ⟨y, hy⟩
      refine ⟨n, y, ?_⟩
      rw [h, hy]
      ring
    · rw [hsum_mod, hm0, hn4] at hsumtarget; norm_num at hsumtarget
  · rcases putnam_1974_a3_int_sq_mod8_cases n with hn0 | hn1 | hn4
    · rcases putnam_1974_a3_four_mul_of_sq_emod8_eq_zero hn0 with ⟨y, hy⟩
      refine ⟨m, y, ?_⟩
      rw [h, hy]
      ring
    · rw [hsum_mod, hm1, hn1] at hsumtarget; norm_num at hsumtarget
    · rw [hsum_mod, hm1, hn4] at hsumtarget; norm_num at hsumtarget
  · rcases putnam_1974_a3_int_sq_mod8_cases n with hn0 | hn1 | hn4
    · rw [hsum_mod, hm4, hn0] at hsumtarget; norm_num at hsumtarget
    · rw [hsum_mod, hm4, hn1] at hsumtarget; norm_num at hsumtarget
    · rw [hsum_mod, hm4, hn4] at hsumtarget; norm_num at hsumtarget

lemma putnam_1974_a3_exists_formB_of_sum_sq_mod8_five {p : ℕ} {m n : ℤ}
    (hp8 : p ≡ 5 [MOD 8]) (h : (p : ℤ) = m ^ 2 + n ^ 2) :
    ∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 4 * x * y + 5 * y ^ 2 := by
  have hp5_nat : p % 8 = 5 := by simpa [Nat.ModEq] using hp8
  have hp5_int : (p % 8 : ℤ) = 5 := by exact_mod_cast hp5_nat
  have hpmod_eq : (p % 8 : ℤ) = (m ^ 2 + n ^ 2) % 8 :=
    putnam_1974_a3_nat_mod8_eq_sum_sq_mod8 h
  have hsumtarget : (m ^ 2 + n ^ 2) % 8 = 5 := hpmod_eq ▸ hp5_int
  have hsum_mod : (m ^ 2 + n ^ 2) % 8 = (m ^ 2 % 8 + n ^ 2 % 8) % 8 := by
    rw [Int.add_emod]
  rcases putnam_1974_a3_int_sq_mod8_cases m with hm0 | hm1 | hm4
  · rcases putnam_1974_a3_int_sq_mod8_cases n with hn0 | hn1 | hn4
    · rw [hsum_mod, hm0, hn0] at hsumtarget; norm_num at hsumtarget
    · rw [hsum_mod, hm0, hn1] at hsumtarget; norm_num at hsumtarget
    · rw [hsum_mod, hm0, hn4] at hsumtarget; norm_num at hsumtarget
  · rcases putnam_1974_a3_int_sq_mod8_cases n with hn0 | hn1 | hn4
    · rw [hsum_mod, hm1, hn0] at hsumtarget; norm_num at hsumtarget
    · rw [hsum_mod, hm1, hn1] at hsumtarget; norm_num at hsumtarget
    · rcases putnam_1974_a3_two_mul_odd_of_sq_emod8_eq_four hn4 with ⟨y, hy, hyodd⟩
      have hmodd : Odd m := putnam_1974_a3_odd_of_sq_emod8_eq_one hm1
      have hx_exists : ∃ x : ℤ, m = 2 * x + y := by
        have heven : Even (m - y) := Odd.sub_odd hmodd hyodd
        rcases heven with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        omega
      rcases hx_exists with ⟨x, hx⟩
      refine ⟨x, y, ?_⟩
      rw [h, hx, hy]
      ring
  · rcases putnam_1974_a3_int_sq_mod8_cases n with hn0 | hn1 | hn4
    · rw [hsum_mod, hm4, hn0] at hsumtarget; norm_num at hsumtarget
    · rcases putnam_1974_a3_two_mul_odd_of_sq_emod8_eq_four hm4 with ⟨y, hy, hyodd⟩
      have hnodd : Odd n := putnam_1974_a3_odd_of_sq_emod8_eq_one hn1
      have hx_exists : ∃ x : ℤ, n = 2 * x + y := by
        have heven : Even (n - y) := Odd.sub_odd hnodd hyodd
        rcases heven with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        omega
      rcases hx_exists with ⟨x, hx⟩
      refine ⟨x, y, ?_⟩
      rw [h, hx, hy]
      ring
    · rw [hsum_mod, hm4, hn4] at hsumtarget; norm_num at hsumtarget

lemma putnam_1974_a3_gt_two_of_prime_mod8_ne_two {p r : ℕ} (hp : p.Prime)
    (hp8 : p ≡ r [MOD 8]) (hr : ¬ 2 ≡ r [MOD 8]) : p > 2 := by
  have hnot2 : p ≠ 2 := by
    intro hp2
    subst p
    exact hr hp8
  have hle : 2 ≤ p := hp.two_le
  omega

/--
A well-known theorem asserts that a prime $p > 2$ can be written as the sum of two perfect squres if and only if $p \equiv 1 \bmod 4$. Find which primes $p > 2$ can be written in each of the following forms, using (not necessarily positive) integers $x$ and $y$: (a) $x^2 + 16y^2$, (b) $4x^2 + 4xy + 5y^2$.
-/
theorem putnam_1974_a3
(assmption : ∀ p : ℕ, p.Prime ∧ p > 2 → ((∃ m n : ℤ, p = m^2 + n^2) ↔ p ≡ 1 [MOD 4]))
: ∀ p : ℕ, ((p.Prime ∧ p > 2 ∧ (∃ x y : ℤ, p = x^2 + 16*y^2)) ↔ p ∈ putnam_1974_a3_solution.1) ∧ ((p.Prime ∧ p > 2 ∧ (∃ x y : ℤ, p = 4*x^2 + 4*x*y + 5*y^2)) ↔ p ∈ putnam_1974_a3_solution.2) :=
by
  intro p
  change ((p.Prime ∧ p > 2 ∧ (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 16 * y ^ 2)) ↔
      p.Prime ∧ p ≡ 1 [MOD 8]) ∧
    ((p.Prime ∧ p > 2 ∧
        (∃ x y : ℤ, (p : ℤ) = 4 * x ^ 2 + 4 * x * y + 5 * y ^ 2)) ↔
      p.Prime ∧ p ≡ 5 [MOD 8])
  constructor
  · constructor
    · rintro ⟨hp, hp2, x, y, hxy⟩
      exact ⟨hp, putnam_1974_a3_mod8_one_of_prime_sq_add_16sq hp hp2 hxy⟩
    · rintro ⟨hp, hp8⟩
      have hp2 : p > 2 :=
        putnam_1974_a3_gt_two_of_prime_mod8_ne_two hp hp8 (by norm_num [Nat.ModEq])
      have hp4 : p ≡ 1 [MOD 4] :=
        Nat.ModEq.of_dvd (by norm_num : 4 ∣ 8) hp8
      rcases (assmption p ⟨hp, hp2⟩).2 hp4 with ⟨m, n, hmn⟩
      exact ⟨hp, hp2, putnam_1974_a3_exists_formA_of_sum_sq_mod8_one hp8 hmn⟩
  · constructor
    · rintro ⟨hp, hp2, x, y, hxy⟩
      exact ⟨hp, putnam_1974_a3_mod8_five_of_prime_formB hp hp2 hxy⟩
    · rintro ⟨hp, hp8⟩
      have hp2 : p > 2 :=
        putnam_1974_a3_gt_two_of_prime_mod8_ne_two hp hp8 (by norm_num [Nat.ModEq])
      have hp4' : p ≡ 5 [MOD 4] :=
        Nat.ModEq.of_dvd (by norm_num : 4 ∣ 8) hp8
      have h51 : 5 ≡ 1 [MOD 4] := by norm_num [Nat.ModEq]
      have hp4 : p ≡ 1 [MOD 4] := hp4'.trans h51
      rcases (assmption p ⟨hp, hp2⟩).2 hp4 with ⟨m, n, hmn⟩
      exact ⟨hp, hp2, putnam_1974_a3_exists_formB_of_sum_sq_mod8_five hp8 hmn⟩
