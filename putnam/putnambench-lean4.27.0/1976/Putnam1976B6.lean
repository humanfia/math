import Mathlib

open Polynomial Filter Topology ProbabilityTheory MeasureTheory

private lemma putnam_1976_b6_mul_mod_four_eq_three {a b : ℕ} (h : (a * b) % 4 = 3) :
    a % 4 = 3 ∨ b % 4 = 3 := by
  have hprod : ((a % 4) * (b % 4)) % 4 = 3 := by
    simpa [Nat.mul_mod] using h
  have ha_lt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  have hb_lt : b % 4 < 4 := Nat.mod_lt b (by norm_num)
  interval_cases a % 4 <;> interval_cases b % 4 <;> omega

private lemma putnam_1976_b6_exists_prime_dvd_mod_four_eq_three {n : ℕ}
    (hn : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  revert hn
  refine Nat.strong_induction_on n ?_
  intro n ih hn
  by_cases hp : n.Prime
  · exact ⟨n, hp, dvd_rfl, hn⟩
  have hn2 : 2 ≤ n := by omega
  rcases (Nat.not_prime_iff_exists_mul_eq hn2).1 hp with ⟨a, b, ha_lt, hb_lt, hmul⟩
  have hmod : (a * b) % 4 = 3 := by simpa [hmul] using hn
  rcases putnam_1976_b6_mul_mod_four_eq_three hmod with ha_mod | hb_mod
  · rcases ih a ha_lt ha_mod with ⟨p, hp, hpa, hpmod⟩
    exact ⟨p, hp, hpa.trans ⟨b, hmul.symm⟩, hpmod⟩
  · rcases ih b hb_lt hb_mod with ⟨p, hp, hpb, hpmod⟩
    exact ⟨p, hp, hpb.trans ⟨a, by simpa [mul_comm] using hmul.symm⟩, hpmod⟩

private lemma putnam_1976_b6_odd_geom_sum_iff_even_exp {p e : ℕ} (hpodd : Odd p) :
    Odd (∑ k ∈ Finset.range (e + 1), p ^ k) ↔ Even e := by
  rw [Finset.odd_sum_iff_odd_card_odd]
  have hfilter : ({x ∈ Finset.range (e + 1) | Odd (p ^ x)} : Finset ℕ) =
      Finset.range (e + 1) := by
    ext k
    simp [hpodd.pow]
  rw [hfilter, Finset.card_range]
  simpa [Nat.not_odd_iff_even] using (Nat.odd_add_one (n := e))

private lemma putnam_1976_b6_exists_sq_of_even_factorization {n : ℕ} (hn : n ≠ 0)
    (hfac : ∀ p : ℕ, p.Prime → Even (n.factorization p)) : ∃ a : ℕ, a ^ 2 = n := by
  refine ⟨Nat.floorRoot 2 n, ?_⟩
  apply Nat.eq_of_factorization_eq
    (by exact pow_ne_zero 2 (Nat.floorRoot_ne_zero.2 ⟨by norm_num, hn⟩)) hn
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_pow, Nat.factorization_floorRoot]
    have hdiv : 2 ∣ n.factorization p := even_iff_two_dvd.mp (hfac p hp)
    simpa [Finsupp.floorDiv_def, Nat.mul_comm] using (Nat.mul_div_cancel' hdiv)
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

private lemma putnam_1976_b6_odd_part_square_of_odd_prime_exponents_even {N e m : ℕ}
    (hmodd : Odd m) (hN : N = 2 ^ e * m)
    (hoddfac : ∀ p : ℕ, p ∈ N.primeFactors → p ≠ 2 → Even (N.factorization p)) :
    ∃ a : ℕ, a ^ 2 = m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    norm_num at hmodd
  apply putnam_1976_b6_exists_sq_of_even_factorization hm0
  intro p hp
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd hmodd.not_two_dvd_nat]
    norm_num
  · by_cases hpm : p ∣ m
    · have hp_not_dvd_two_pow : ¬ p ∣ 2 ^ e := by
        intro hdiv
        have hpdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdiv
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdvd2)
      have hfac_eq : N.factorization p = m.factorization p := by
        rw [hN, Nat.factorization_mul (pow_ne_zero e (by norm_num : (2 : ℕ) ≠ 0)) hm0]
        rw [Finsupp.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_two_pow]
        simp
      have hN0 : N ≠ 0 := by
        rw [hN]
        exact mul_ne_zero (pow_ne_zero e (by norm_num : (2 : ℕ) ≠ 0)) hm0
      have hp_mem_N : p ∈ N.primeFactors := by
        exact Nat.mem_primeFactors.mpr
          ⟨hp, by rw [hN]; exact dvd_mul_of_dvd_right hpm (2 ^ e), hN0⟩
      have hEvenN := hoddfac p hp_mem_N hp2
      rwa [hfac_eq] at hEvenN
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      norm_num

/--
Let $\sigma(N)$ denote the sum of all positive integer divisors of $N$, including $1$ and $N$. Call a positive integer $N$ \textit{quasiperfect} if $\sigma(N) = 2N + 1$. Prove that every quasiperfect number is the square of an odd integer.
-/
theorem putnam_1976_b6
(σ : ℕ → ℤ)
(hσ : σ = fun N : ℕ => ∑ d ∈ Nat.divisors N, (d : ℤ))
(quasiperfect : ℕ → Prop)
(quasiperfect_def : ∀ N, quasiperfect N ↔ σ N = 2*N + 1)
: ∀ N : ℕ, quasiperfect N → ∃ m : ℤ, Odd m ∧ m^2 = N :=
by
  intro N hq
  classical
  let S : ℕ := ∑ d ∈ Nat.divisors N, d
  have hqeq : σ N = 2 * (N : ℤ) + 1 := (quasiperfect_def N).mp hq
  have hS_int : (S : ℤ) = 2 * (N : ℤ) + 1 := by
    rw [hσ] at hqeq
    simpa [S] using hqeq
  have hS_nat : S = 2 * N + 1 := by
    exact_mod_cast hS_int
  have hN0 : N ≠ 0 := by
    intro h0
    have htmp := hS_nat
    simp [S, h0] at htmp
  have hSodd : Odd S := by
    rw [hS_nat]
    exact odd_two_mul_add_one N
  let D : ℕ → ℕ := fun p => ∑ k ∈ Finset.range (N.factorization p + 1), p ^ k
  have hprod_eq_S : (∏ p ∈ N.primeFactors, D p) = S := by
    simpa [S, D] using (Nat.sum_divisors (n := N) hN0).symm
  have hprod_odd : Odd (∏ p ∈ N.primeFactors, D p) := by
    rw [hprod_eq_S]
    exact hSodd
  have hfactor_odd : ∀ p : ℕ, p ∈ N.primeFactors → Odd (D p) := by
    intro p hp_mem
    by_contra hnot
    have hEven : Even (D p) := Nat.not_odd_iff_even.mp hnot
    have hprodEven : Even (∏ q ∈ N.primeFactors, D q) := by
      exact even_iff_two_dvd.mpr
        ((even_iff_two_dvd.mp hEven).trans (Finset.dvd_prod_of_mem D hp_mem))
    exact (Nat.not_even_iff_odd.mpr hprod_odd) hprodEven
  have hoddfac : ∀ p : ℕ, p ∈ N.primeFactors → p ≠ 2 → Even (N.factorization p) := by
    intro p hp_mem hp2
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpodd : Odd p := hpprime.odd_of_ne_two hp2
    exact (putnam_1976_b6_odd_geom_sum_iff_even_exp hpodd).mp
      (by simpa [D] using hfactor_odd p hp_mem)
  rcases Nat.exists_eq_two_pow_mul_odd hN0 with ⟨e, m, hmodd, hNdecomp⟩
  have he_zero : e = 0 := by
    by_contra he_ne
    have hepos : 0 < e := Nat.pos_of_ne_zero he_ne
    rcases putnam_1976_b6_odd_part_square_of_odd_prime_exponents_even
        hmodd hNdecomp hoddfac with
      ⟨a, ha_sq⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      norm_num at hmodd
    have hfac2 : N.factorization 2 = e := by
      rw [hNdecomp, Nat.factorization_mul (pow_ne_zero e (by norm_num : (2 : ℕ) ≠ 0)) hm0]
      rw [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow]
      rw [Nat.factorization_eq_zero_of_not_dvd hmodd.not_two_dvd_nat]
      simp [Nat.prime_two.factorization_self]
    have h2dvd_pow : 2 ∣ 2 ^ e := by
      cases e with
      | zero => omega
      | succ e => simp [pow_succ']
    have h2mem : 2 ∈ N.primeFactors := by
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two, by rw [hNdecomp]; exact dvd_mul_of_dvd_left h2dvd_pow m, hN0⟩
    have hgeom : D 2 = mersenne (e + 1) := by
      dsimp [D]
      rw [hfac2]
      rw [Nat.geomSum_eq (by norm_num : 2 ≤ 2)]
      simp [mersenne]
    have hG_dvd_prod : mersenne (e + 1) ∣ ∏ p ∈ N.primeFactors, D p := by
      simpa [hgeom] using Finset.dvd_prod_of_mem D h2mem
    have hG_dvd_rhs : mersenne (e + 1) ∣ 2 * N + 1 :=
      hG_dvd_prod.trans (by rw [hprod_eq_S, hS_nat])
    let G : ℕ := mersenne (e + 1)
    have hzero : ((2 * N + 1 : ℕ) : ZMod G) = 0 := by
      exact (ZMod.natCast_eq_zero_iff (2 * N + 1) G).2 hG_dvd_rhs
    have hzero2 : ((2 ^ (e + 1) * a ^ 2 + 1 : ℕ) : ZMod G) = 0 := by
      rw [hNdecomp, ← ha_sq] at hzero
      convert hzero using 2
      ring_nf
    have hpow : ((2 ^ (e + 1) : ℕ) : ZMod G) = 1 := by
      dsimp [G]
      have hsucc : mersenne (e + 1) + 1 = 2 ^ (e + 1) := succ_mersenne (e + 1)
      conv_lhs => rw [← hsucc]
      rw [Nat.cast_add]
      simp
    have hroot : (a : ZMod G) ^ 2 = -1 := by
      have hpow' : (2 : ZMod G) ^ (e + 1) = 1 := by
        simpa using hpow
      norm_num at hzero2
      rw [hpow', one_mul] at hzero2
      rw [eq_neg_iff_add_eq_zero]
      simpa using hzero2
    have hsquare_neg : IsSquare (-1 : ZMod G) := by
      rw [isSquare_iff_exists_sq]
      exact ⟨(a : ZMod G), hroot.symm⟩
    have hGmod : G % 4 = 3 := by
      dsimp [G]
      exact mersenne_mod_four (n := e + 1) (by omega)
    rcases putnam_1976_b6_exists_prime_dvd_mod_four_eq_three hGmod with
      ⟨p, hpprime, hpdvdG, hpmod⟩
    have hG0 : G ≠ 0 := by omega
    have hp_mem_G : p ∈ G.primeFactors := Nat.mem_primeFactors.mpr ⟨hpprime, hpdvdG, hG0⟩
    exact (Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      hp_mem_G hsquare_neg) hpmod
  have hNodd : Odd N := by
    rw [hNdecomp, he_zero]
    simpa using hmodd
  have hfac_all : ∀ p : ℕ, p.Prime → Even (N.factorization p) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd hNodd.not_two_dvd_nat]
      norm_num
    · by_cases hp_mem : p ∈ N.primeFactors
      · exact hoddfac p hp_mem hp2
      · have hp_not_dvd : ¬ p ∣ N := by
          intro hdiv
          exact hp_mem (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hN0⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd]
        norm_num
  rcases putnam_1976_b6_exists_sq_of_even_factorization hN0 hfac_all with ⟨a, ha_sq⟩
  have ha_odd_nat : Odd a := by
    have ha2_odd : Odd (a ^ 2) := by
      rw [ha_sq]
      exact hNodd
    exact (Nat.odd_pow_iff (by norm_num : 2 ≠ 0)).mp ha2_odd
  refine ⟨(a : ℤ), ?_, ?_⟩
  · exact_mod_cast ha_odd_nat
  · exact_mod_cast ha_sq
