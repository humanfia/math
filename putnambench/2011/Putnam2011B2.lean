import Mathlib

open Topology Filter Matrix

abbrev putnam_2011_b2_solution : Set ℕ := {2, 5}
-- {2, 5}

private def putnam_2011_b2_witnesses : Finset (Fin 3 → ℕ) :=
  { ![(2 : ℕ), 5, 3], ![3, 5, 2], ![2, 7, 5], ![5, 7, 2],
    ![2, 11, 5], ![5, 11, 2], ![2, 5, 2] }

private def putnam_2011_b2_upper_plus (t : ℕ) : Finset (Fin 3 → ℕ) :=
  { ![(2 : ℕ), t + 2, t], ![t, t + 2, 2],
    ![2, 2 * t + 1, t], ![t, 2 * t + 1, 2],
    ![2, t, (t - 1) / 2], ![(t - 1) / 2, t, 2] }

private def putnam_2011_b2_upper_minus (t : ℕ) : Finset (Fin 3 → ℕ) :=
  { ![(2 : ℕ), t, t - 2], ![t - 2, t, 2],
    ![2, 2 * t + 1, t], ![t, 2 * t + 1, 2],
    ![2, t, (t - 1) / 2], ![(t - 1) / 2, t, 2] }

private lemma putnam_2011_b2_factor_two_primes_sum {a b p r q : ℕ}
    (hp : p.Prime) (hr : r.Prime) (ha : 0 < a) (hb : 0 < b)
    (hprod : a * b = p * r) (hsum : a + b = q) :
    q = p + r ∨ q = p * r + 1 := by
  have hp_dvd_ab : p ∣ a * b := by
    rw [hprod]
    exact dvd_mul_right p r
  by_cases hpa : p ∣ a
  · rcases hpa with ⟨a', rfl⟩
    have hcancel : a' * b = r := by
      apply mul_left_cancel₀ hp.ne_zero
      calc
        p * (a' * b) = p * a' * b := by ac_rfl
        _ = p * r := hprod
    have ha'dvd : a' ∣ r := ⟨b, hcancel.symm⟩
    rcases (Nat.dvd_prime hr).mp ha'dvd with ha'1 | ha'r
    · left
      subst a'
      have hb_eq : b = r := by simpa using hcancel
      subst b
      omega
    · right
      subst a'
      have hb_eq : b = 1 := by
        exact mul_left_cancel₀ hr.ne_zero (by simpa [mul_comm] using hcancel)
      subst b
      omega
  · have hpb : p ∣ b := (hp.dvd_mul.mp hp_dvd_ab).resolve_left hpa
    rcases hpb with ⟨b', rfl⟩
    have hcancel : a * b' = r := by
      apply mul_right_cancel₀ hp.ne_zero
      calc
        a * b' * p = a * (p * b') := by ac_rfl
        _ = p * r := hprod
        _ = r * p := by ac_rfl
    have hadvd : a ∣ r := ⟨b', hcancel.symm⟩
    rcases (Nat.dvd_prime hr).mp hadvd with ha1 | har
    · right
      subst a
      have hb'_eq : b' = r := by simpa using hcancel
      subst b'
      omega
    · left
      subst a
      have hb'_eq : b' = 1 := by
        exact mul_left_cancel₀ hr.ne_zero (by simpa [mul_comm] using hcancel)
      subst b'
      omega

private lemma putnam_2011_b2_root_forms {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hx : ∃ x : ℚ, (p : ℚ) * x ^ 2 + (q : ℚ) * x + (r : ℚ) = 0) :
    q = p + r ∨ q = p * r + 1 := by
  rcases hx with ⟨x, hx⟩
  have hdiscq :
      discrim (p : ℚ) (q : ℚ) (r : ℚ) =
        (2 * (p : ℚ) * x + (q : ℚ)) ^ 2 := by
    exact discrim_eq_sq_of_quadratic_eq_zero (by simpa [pow_two] using hx)
  have hRatSquare :
      IsSquare ((((q : ℤ)^2 - 4 * (p : ℤ) * (r : ℤ) : ℤ) : ℚ)) := by
    refine ⟨2 * (p : ℚ) * x + (q : ℚ), ?_⟩
    calc
      ((((q : ℤ)^2 - 4 * (p : ℤ) * (r : ℤ) : ℤ) : ℚ))
          = discrim (p : ℚ) (q : ℚ) (r : ℚ) := by
              simp [discrim]
      _ = (2 * (p : ℚ) * x + (q : ℚ)) *
            (2 * (p : ℚ) * x + (q : ℚ)) := by
              simpa [pow_two] using hdiscq
  have hIntSquare : IsSquare ((q : ℤ)^2 - 4 * (p : ℤ) * (r : ℤ) : ℤ) := by
    exact Rat.isSquare_intCast_iff.mp hRatSquare
  rcases (isSquare_iff_exists_sq _).mp hIntSquare with ⟨z, hD⟩
  have hq_ne_two : q ≠ 2 := by
    intro hq2
    have hp2z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hr2z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr.two_le
    nlinarith [hD, sq_nonneg z, hp2z, hr2z]
  have hqodd : Odd q := hq.odd_of_ne_two hq_ne_two
  have hqoddz : Odd (q : ℤ) := hqodd.natCast
  have hDodd : Odd (((q : ℤ)^2 - 4 * (p : ℤ) * (r : ℤ) : ℤ)) := by
    have hq2odd : Odd ((q : ℤ)^2) := hqoddz.pow
    have heven : Even (4 * (p : ℤ) * (r : ℤ)) := by
      use 2 * (p : ℤ) * (r : ℤ)
      ring
    exact hq2odd.sub_even heven
  have hzodd : Odd z := by
    have hz2odd : Odd (z ^ 2) := by simpa [hD] using hDodd
    exact Int.Odd.of_mul_left (by simpa [pow_two] using hz2odd)
  have hp_posz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hr_posz : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
  have hfour_pos : (0 : ℤ) < 4 * (p : ℤ) * (r : ℤ) := by positivity
  have hzsq_lt : z ^ 2 < (q : ℤ)^2 := by nlinarith [hD, hfour_pos]
  have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have habslt : |z| < (q : ℤ) := abs_lt_of_sq_lt_sq hzsq_lt hq_nonneg
  have hz_lt_q : z < (q : ℤ) := (abs_lt.mp habslt).2
  have hneg_lt_z : -(q : ℤ) < z := (abs_lt.mp habslt).1
  have hsub_pos : 0 < (q : ℤ) - z := by linarith
  have hadd_pos : 0 < (q : ℤ) + z := by linarith
  have hsub_even : Even ((q : ℤ) - z) := hqoddz.sub_odd hzodd
  have hadd_even : Even ((q : ℤ) + z) := hqoddz.add_odd hzodd
  rcases even_iff_exists_two_mul.mp hsub_even with ⟨aZ, haZ⟩
  rcases even_iff_exists_two_mul.mp hadd_even with ⟨bZ, hbZ⟩
  have haZ_pos : 0 < aZ := by nlinarith [hsub_pos, haZ]
  have hbZ_pos : 0 < bZ := by nlinarith [hadd_pos, hbZ]
  let a : ℕ := aZ.toNat
  let b : ℕ := bZ.toNat
  have haZ_cast : (a : ℤ) = aZ := Int.toNat_of_nonneg (le_of_lt haZ_pos)
  have hbZ_cast : (b : ℤ) = bZ := Int.toNat_of_nonneg (le_of_lt hbZ_pos)
  have hfac : ((q : ℤ) - z) * ((q : ℤ) + z) = 4 * (p : ℤ) * (r : ℤ) := by
    nlinarith [hD]
  have hprodZ : aZ * bZ = (p : ℤ) * (r : ℤ) := by nlinarith [hfac, haZ, hbZ]
  have hsumZ : aZ + bZ = (q : ℤ) := by nlinarith [haZ, hbZ]
  have hprodZ' : (a : ℤ) * (b : ℤ) = (p : ℤ) * (r : ℤ) := by
    simpa [haZ_cast, hbZ_cast] using hprodZ
  have hsumZ' : (a : ℤ) + (b : ℤ) = (q : ℤ) := by
    simpa [haZ_cast, hbZ_cast] using hsumZ
  have hprodNat : a * b = p * r := by exact_mod_cast hprodZ'
  have hsumNat : a + b = q := by exact_mod_cast hsumZ'
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  exact putnam_2011_b2_factor_two_primes_sum hp hr ha_pos hb_pos hprodNat hsumNat

private lemma putnam_2011_b2_one_of_two {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hform : q = p + r ∨ q = p * r + 1) : p = 2 ∨ r = 2 := by
  by_contra h
  push_neg at h
  rcases h with ⟨hpne, hrne⟩
  have hpodd : Odd p := hp.odd_of_ne_two hpne
  have hrodd : Odd r := hr.odd_of_ne_two hrne
  rcases hform with hsum | hprod
  · have hqeven : Even q := by
      rw [hsum]
      exact hpodd.add_odd hrodd
    have hq2 : q = 2 := hq.even_iff.mp hqeven
    have hp2 : 2 ≤ p := hp.two_le
    have hr2 : 2 ≤ r := hr.two_le
    omega
  · have hqeven : Even q := by
      rw [hprod]
      exact (hpodd.mul hrodd).add_one
    have hq2 : q = 2 := hq.even_iff.mp hqeven
    have hp2 : 2 ≤ p := hp.two_le
    have hr2 : 2 ≤ r := hr.two_le
    have hmul : 4 ≤ p * r := by nlinarith [Nat.mul_le_mul hp2 hr2]
    omega

private lemma putnam_2011_b2_not_prime_add_two_of_mod_one {t : ℕ}
    (ht : t.Prime) (hmod : t % 3 = 1) : ¬ (t + 2).Prime := by
  intro hp
  have hdiv : 3 ∣ t + 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h3eq : 3 = t + 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv
  have ht2 : 2 ≤ t := ht.two_le
  omega

private lemma putnam_2011_b2_not_prime_sub_two_of_mod_two {t : ℕ}
    (ht : t.Prime) (ht5 : t ≠ 5) (hmod : t % 3 = 2) : ¬ (t - 2).Prime := by
  intro hp
  have ht2 : 2 ≤ t := ht.two_le
  have hdiv : 3 ∣ t - 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h3eq : 3 = t - 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdiv
  omega

private lemma putnam_2011_b2_mem_witnesses
    (S : Set (Fin 3 → ℕ))
    (hS : S = {s : Fin 3 → ℕ | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧
      ∃ x : ℚ, (s 0) * x ^ 2 + (s 1) * x + (s 2) = 0})
    {s : Fin 3 → ℕ} (hs : s ∈ putnam_2011_b2_witnesses) : s ∈ S := by
  simp [putnam_2011_b2_witnesses] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-1 : ℚ); norm_num⟩
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-1 : ℚ); norm_num⟩
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-1 : ℚ); norm_num⟩
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-1 : ℚ); norm_num⟩
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-(1 : ℚ) / 2); norm_num⟩
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-(1 : ℚ) / 5); norm_num⟩
  · rw [hS]; simp; exact ⟨by norm_num, by norm_num, by norm_num, by use (-(1 : ℚ) / 2); norm_num⟩

private lemma putnam_2011_b2_witnesses_contain {t : ℕ} (ht : t = 2 ∨ t = 5)
    {s : Fin 3 → ℕ} (hs : s ∈ putnam_2011_b2_witnesses) :
    ∃ i : Fin 3, s i = t := by
  simp [putnam_2011_b2_witnesses] at hs
  rcases ht with rfl | rfl
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private lemma putnam_2011_b2_lower_bound
    (S : Set (Fin 3 → ℕ)) (t : ℕ)
    (hS : S = {s : Fin 3 → ℕ | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧
      ∃ x : ℚ, (s 0) * x ^ 2 + (s 1) * x + (s 2) = 0})
    (ht : t = 2 ∨ t = 5) :
    ({s ∈ S | ∃ i : Fin 3, s i = t}.encard ≥ 7) := by
  have hWcard : ((putnam_2011_b2_witnesses : Set (Fin 3 → ℕ)).encard) = 7 := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    native_decide
  have hsub :
      (putnam_2011_b2_witnesses : Set (Fin 3 → ℕ)) ⊆
        {s ∈ S | ∃ i : Fin 3, s i = t} := by
    intro s hs
    exact ⟨putnam_2011_b2_mem_witnesses S hS hs,
      putnam_2011_b2_witnesses_contain ht hs⟩
  have hle := Set.encard_le_encard hsub
  rw [hWcard] at hle
  exact hle

private lemma putnam_2011_b2_subset_upper_plus_core {s : Fin 3 → ℕ} {t : ℕ}
    (ht2 : t ≠ 2) (hnoSub : ¬ (t - 2).Prime)
    (hp : (s 0).Prime) (_hq : (s 1).Prime) (hr : (s 2).Prime)
    (hforms : s 1 = s 0 + s 2 ∨ s 1 = s 0 * s 2 + 1)
    (hp2r2 : s 0 = 2 ∨ s 2 = 2)
    (hcont : ∃ i : Fin 3, s i = t) :
    s ∈ putnam_2011_b2_upper_plus t := by
  rcases hforms with hsum | hprod
  · rcases hp2r2 with hp2 | hr2
    · rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have ht : t = 2 := by omega
        contradiction
      · have hs2 : s 2 = t - 2 := by omega
        exact False.elim (hnoSub (by simpa [hs2] using hr))
      · have hs1 : s 1 = t + 2 := by omega
        have hs_eq : s = ![(2 : ℕ), t + 2, t] := by
          funext j
          fin_cases j <;> simp [hp2, hs1, hi]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_plus]
    · rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have hs1 : s 1 = t + 2 := by omega
        have hs_eq : s = ![t, t + 2, (2 : ℕ)] := by
          funext j
          fin_cases j <;> simp [hr2, hs1, hi]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_plus]
      · have hs0 : s 0 = t - 2 := by omega
        exact False.elim (hnoSub (by simpa [hs0] using hp))
      · have ht : t = 2 := by omega
        contradiction
  · rcases hp2r2 with hp2 | hr2
    · have hprod2 : s 1 = 2 * s 2 + 1 := by simpa [hp2] using hprod
      rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have ht : t = 2 := by omega
        contradiction
      · have hs2 : s 2 = (t - 1) / 2 := by
          have ht_eq : t = 2 * (s 2) + 1 := by omega
          rw [ht_eq]
          omega
        have hs_eq : s = ![(2 : ℕ), t, (t - 1) / 2] := by
          funext j
          fin_cases j <;> simp [hp2, hi, hs2]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_plus]
      · have hs1 : s 1 = 2 * t + 1 := by omega
        have hs_eq : s = ![(2 : ℕ), 2 * t + 1, t] := by
          funext j
          fin_cases j <;> simp [hp2, hi, hs1]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_plus]
    · have hprod2 : s 1 = s 0 * 2 + 1 := by simpa [hr2] using hprod
      rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have hs1 : s 1 = 2 * t + 1 := by omega
        have hs_eq : s = ![t, 2 * t + 1, (2 : ℕ)] := by
          funext j
          fin_cases j <;> simp [hr2, hi, hs1]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_plus]
      · have hs0 : s 0 = (t - 1) / 2 := by
          have ht_eq : t = 2 * (s 0) + 1 := by omega
          rw [ht_eq]
          omega
        have hs_eq : s = ![(t - 1) / 2, t, (2 : ℕ)] := by
          funext j
          fin_cases j <;> simp [hr2, hi, hs0]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_plus]
      · have ht : t = 2 := by omega
        contradiction

private lemma putnam_2011_b2_subset_upper_minus_core {s : Fin 3 → ℕ} {t : ℕ}
    (ht2 : t ≠ 2) (hnoAdd : ¬ (t + 2).Prime)
    (_hp : (s 0).Prime) (hq : (s 1).Prime) (_hr : (s 2).Prime)
    (hforms : s 1 = s 0 + s 2 ∨ s 1 = s 0 * s 2 + 1)
    (hp2r2 : s 0 = 2 ∨ s 2 = 2)
    (hcont : ∃ i : Fin 3, s i = t) :
    s ∈ putnam_2011_b2_upper_minus t := by
  rcases hforms with hsum | hprod
  · rcases hp2r2 with hp2 | hr2
    · rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have ht : t = 2 := by omega
        contradiction
      · have hs2 : s 2 = t - 2 := by omega
        have hs_eq : s = ![(2 : ℕ), t, t - 2] := by
          funext j
          fin_cases j <;> simp [hp2, hi, hs2]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_minus]
      · have hs1 : s 1 = t + 2 := by omega
        exact False.elim (hnoAdd (by simpa [hs1] using hq))
    · rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have hs1 : s 1 = t + 2 := by omega
        exact False.elim (hnoAdd (by simpa [hs1] using hq))
      · have hs0 : s 0 = t - 2 := by omega
        have hs_eq : s = ![t - 2, t, (2 : ℕ)] := by
          funext j
          fin_cases j <;> simp [hr2, hi, hs0]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_minus]
      · have ht : t = 2 := by omega
        contradiction
  · rcases hp2r2 with hp2 | hr2
    · have hprod2 : s 1 = 2 * s 2 + 1 := by simpa [hp2] using hprod
      rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have ht : t = 2 := by omega
        contradiction
      · have hs2 : s 2 = (t - 1) / 2 := by
          have ht_eq : t = 2 * (s 2) + 1 := by omega
          rw [ht_eq]
          omega
        have hs_eq : s = ![(2 : ℕ), t, (t - 1) / 2] := by
          funext j
          fin_cases j <;> simp [hp2, hi, hs2]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_minus]
      · have hs1 : s 1 = 2 * t + 1 := by omega
        have hs_eq : s = ![(2 : ℕ), 2 * t + 1, t] := by
          funext j
          fin_cases j <;> simp [hp2, hi, hs1]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_minus]
    · have hprod2 : s 1 = s 0 * 2 + 1 := by simpa [hr2] using hprod
      rcases hcont with ⟨i, hi⟩
      fin_cases i <;> simp at hi
      · have hs1 : s 1 = 2 * t + 1 := by omega
        have hs_eq : s = ![t, 2 * t + 1, (2 : ℕ)] := by
          funext j
          fin_cases j <;> simp [hr2, hi, hs1]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_minus]
      · have hs0 : s 0 = (t - 1) / 2 := by
          have ht_eq : t = 2 * (s 0) + 1 := by omega
          rw [ht_eq]
          omega
        have hs_eq : s = ![(t - 1) / 2, t, (2 : ℕ)] := by
          funext j
          fin_cases j <;> simp [hr2, hi, hs0]
        rw [hs_eq]
        simp [putnam_2011_b2_upper_minus]
      · have ht : t = 2 := by omega
        contradiction

private lemma putnam_2011_b2_upper_plus_card (t : ℕ) :
    (putnam_2011_b2_upper_plus t).card ≤ 6 := by
  simpa [putnam_2011_b2_upper_plus] using
    (Finset.card_le_six
      (a := ![(2 : ℕ), t + 2, t]) (b := ![t, t + 2, 2])
      (c := ![2, 2 * t + 1, t]) (d := ![t, 2 * t + 1, 2])
      (e := ![2, t, (t - 1) / 2]) (f := ![(t - 1) / 2, t, 2]))

private lemma putnam_2011_b2_upper_minus_card (t : ℕ) :
    (putnam_2011_b2_upper_minus t).card ≤ 6 := by
  simpa [putnam_2011_b2_upper_minus] using
    (Finset.card_le_six
      (a := ![(2 : ℕ), t, t - 2]) (b := ![t - 2, t, 2])
      (c := ![2, 2 * t + 1, t]) (d := ![t, 2 * t + 1, 2])
      (e := ![2, t, (t - 1) / 2]) (f := ![(t - 1) / 2, t, 2]))

private lemma putnam_2011_b2_upper_bound
    (S : Set (Fin 3 → ℕ)) (t : ℕ)
    (hS : S = {s : Fin 3 → ℕ | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧
      ∃ x : ℚ, (s 0) * x ^ 2 + (s 1) * x + (s 2) = 0})
    (ht : t.Prime) (ht2 : t ≠ 2) (ht5 : t ≠ 5) :
    ({s ∈ S | ∃ i : Fin 3, s i = t}.encard ≤ 6) := by
  have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hmod with hmod0 | hmod1 | hmod2
  · have ht3 : t = 3 := by
      have hdiv : 3 ∣ t := by
        rw [Nat.dvd_iff_mod_eq_zero]
        exact hmod0
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp hdiv).symm
    have hnoSub : ¬ (t - 2).Prime := by
      subst t
      norm_num
    have hsub :
        {s ∈ S | ∃ i : Fin 3, s i = t} ⊆
          (putnam_2011_b2_upper_plus t : Set (Fin 3 → ℕ)) := by
      intro s hs
      rcases hs with ⟨hsS, hcont⟩
      rw [hS] at hsS
      rcases hsS with ⟨hp, hq, hr, hroot⟩
      have hforms := putnam_2011_b2_root_forms hp hq hr hroot
      have hp2r2 := putnam_2011_b2_one_of_two hp hq hr hforms
      exact putnam_2011_b2_subset_upper_plus_core ht2 hnoSub hp hq hr hforms hp2r2 hcont
    have htarget_le := Set.encard_le_encard hsub
    have hupper : ((putnam_2011_b2_upper_plus t : Set (Fin 3 → ℕ)).encard) ≤ 6 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast putnam_2011_b2_upper_plus_card t
    exact htarget_le.trans hupper
  · have hnoAdd := putnam_2011_b2_not_prime_add_two_of_mod_one ht hmod1
    have hsub :
        {s ∈ S | ∃ i : Fin 3, s i = t} ⊆
          (putnam_2011_b2_upper_minus t : Set (Fin 3 → ℕ)) := by
      intro s hs
      rcases hs with ⟨hsS, hcont⟩
      rw [hS] at hsS
      rcases hsS with ⟨hp, hq, hr, hroot⟩
      have hforms := putnam_2011_b2_root_forms hp hq hr hroot
      have hp2r2 := putnam_2011_b2_one_of_two hp hq hr hforms
      exact putnam_2011_b2_subset_upper_minus_core ht2 hnoAdd hp hq hr hforms hp2r2 hcont
    have htarget_le := Set.encard_le_encard hsub
    have hupper : ((putnam_2011_b2_upper_minus t : Set (Fin 3 → ℕ)).encard) ≤ 6 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast putnam_2011_b2_upper_minus_card t
    exact htarget_le.trans hupper
  · have hnoSub := putnam_2011_b2_not_prime_sub_two_of_mod_two ht ht5 hmod2
    have hsub :
        {s ∈ S | ∃ i : Fin 3, s i = t} ⊆
          (putnam_2011_b2_upper_plus t : Set (Fin 3 → ℕ)) := by
      intro s hs
      rcases hs with ⟨hsS, hcont⟩
      rw [hS] at hsS
      rcases hsS with ⟨hp, hq, hr, hroot⟩
      have hforms := putnam_2011_b2_root_forms hp hq hr hroot
      have hp2r2 := putnam_2011_b2_one_of_two hp hq hr hforms
      exact putnam_2011_b2_subset_upper_plus_core ht2 hnoSub hp hq hr hforms hp2r2 hcont
    have htarget_le := Set.encard_le_encard hsub
    have hupper : ((putnam_2011_b2_upper_plus t : Set (Fin 3 → ℕ)).encard) ≤ 6 := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast putnam_2011_b2_upper_plus_card t
    exact htarget_le.trans hupper

/--
Let $S$ be the set of all ordered triples $(p,q,r)$ of prime numbers for which at least one rational number $x$ satisfies $px^2+qx+r=0$. Which primes appear in seven or more elements of $S$?
-/
theorem putnam_2011_b2
  (S : Set (Fin 3 → ℕ))
  (t : ℕ)
  (hS : S = {s : Fin 3 → ℕ | (s 0).Prime ∧ (s 1).Prime ∧ (s 2).Prime ∧ ∃ x : ℚ, (s 0) * x ^ 2 + (s 1) * x + (s 2) = 0}) :
  (t.Prime ∧ ({s ∈ S | ∃ i : Fin 3, s i = t}.encard ≥ 7))
  ↔ t ∈ putnam_2011_b2_solution :=
by
  constructor
  · rintro ⟨htprime, hmany⟩
    by_contra hnot
    have ht2 : t ≠ 2 := by
      intro ht
      apply hnot
      simp [putnam_2011_b2_solution, ht]
    have ht5 : t ≠ 5 := by
      intro ht
      apply hnot
      simp [putnam_2011_b2_solution, ht]
    have hle6 := putnam_2011_b2_upper_bound S t hS htprime ht2 ht5
    have hlt7 : ({s ∈ S | ∃ i : Fin 3, s i = t}.encard) < 7 :=
      lt_of_le_of_lt hle6 (by norm_num)
    exact (not_le_of_gt hlt7) hmany
  · intro htmem
    have ht : t = 2 ∨ t = 5 := by
      simpa [putnam_2011_b2_solution] using htmem
    constructor
    · rcases ht with rfl | rfl <;> norm_num
    · exact putnam_2011_b2_lower_bound S t hS ht
