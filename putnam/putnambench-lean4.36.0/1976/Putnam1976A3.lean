import Mathlib

abbrev putnam_1976_a3_solution : Set (ℕ × ℕ × ℕ × ℕ) :=
  {(3, 2, 2, 3), (2, 3, 3, 2)}
-- {(3, 2, 2, 3), (2, 3, 3, 2)}

private def putnam_1976_a3_altSum (q s : ℕ) : ℤ :=
  ∑ i ∈ Finset.range s, (q : ℤ) ^ i * (-1 : ℤ) ^ (s - 1 - i)

private lemma putnam_1976_a3_int_modeq_one_of_nat_odd {n : ℕ} (hn : Odd n) :
    (n : ℤ) ≡ 1 [ZMOD 2] := by
  obtain ⟨k, hk⟩ := hn
  rw [Int.modEq_iff_dvd]
  use -k
  omega

private lemma putnam_1976_a3_altSum_odd {q s : ℕ} (hq : Odd q) (hs : Odd s) :
    Odd (putnam_1976_a3_altSum q s) := by
  rw [Int.odd_iff]
  have hqmod : (q : ℤ) ≡ 1 [ZMOD 2] :=
    putnam_1976_a3_int_modeq_one_of_nat_odd hq
  have hnegmod : (-1 : ℤ) ≡ 1 [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    use 1
    norm_num
  have hterms : ∀ i ∈ Finset.range s,
      ((q : ℤ) ^ i * (-1 : ℤ) ^ (s - 1 - i)) ≡ 1 [ZMOD 2] := by
    intro i hi
    simpa using (hqmod.pow i).mul (hnegmod.pow (s - 1 - i))
  have hsum :
      putnam_1976_a3_altSum q s ≡ (∑ i ∈ Finset.range s, (1 : ℤ)) [ZMOD 2] := by
    unfold putnam_1976_a3_altSum
    exact Int.ModEq.sum hterms
  have hsum' : putnam_1976_a3_altSum q s ≡ (s : ℤ) [ZMOD 2] := by
    simpa using hsum
  exact hsum'.trans (putnam_1976_a3_int_modeq_one_of_nat_odd hs)

private lemma putnam_1976_a3_odd_nat_of_int_cast_odd {n : ℕ} (h : Odd (n : ℤ)) :
    Odd n := by
  rw [Int.odd_iff] at h
  rw [Nat.odd_iff]
  exact_mod_cast h

private lemma putnam_1976_a3_odd_dvd_two_pow_eq_one {d n : ℕ} (hdodd : Odd d)
    (hdvd : d ∣ 2 ^ n) : d = 1 := by
  obtain ⟨k, _hk, hdk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hk0 : k = 0 := by
    by_contra hk0
    have heven : Even (2 ^ k) := Even.pow_of_ne_zero (even_two : Even (2 : ℕ)) hk0
    have hoddpow : Odd (2 ^ k) := by simpa [hdk] using hdodd
    exact (Nat.not_even_iff_odd.mpr hoddpow) heven
  simpa [hk0] using hdk

private lemma putnam_1976_a3_two_pow_diff_two_left {a b : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (h : 2 ^ b = 2 ^ a + 2) : a = 1 := by
  by_contra ha1
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have h4a : 4 ∣ 2 ^ a := by
    simpa using (pow_dvd_pow (2 : ℕ) ha2 : 2 ^ 2 ∣ 2 ^ a)
  have h4b : 4 ∣ 2 ^ b := by
    simpa using (pow_dvd_pow (2 : ℕ) hb2 : 2 ^ 2 ∣ 2 ^ b)
  have hsub : 2 ^ b - 2 ^ a = 2 := by
    rw [h, Nat.add_comm, Nat.add_sub_cancel]
  have h4two : 4 ∣ 2 := by
    rw [← hsub]
    exact Nat.dvd_sub h4b h4a
  norm_num at h4two

private lemma putnam_1976_a3_odd_sq_eq_two_pow_add_one {x s : ℕ} (hx : Odd x)
    (h : x ^ 2 = 2 ^ s + 1) : x = 3 ∧ s = 3 := by
  have hprod : (x - 1) * (x + 1) = 2 ^ s := by
    have hsub : x ^ 2 - 1 = 2 ^ s := by
      rw [h, Nat.add_sub_cancel]
    rw [mul_comm]
    simpa [one_pow] using (by
      rw [← Nat.pow_two_sub_pow_two x 1]
      simpa [one_pow] using hsub)
  have hxpos : 0 < x := Odd.pos hx
  have hxne1 : x ≠ 1 := by
    intro hx1
    subst x
    have hpos : 0 < 2 ^ s := pow_pos (by norm_num : 0 < (2 : ℕ)) s
    omega
  have hxn2 : x ≠ 2 := by
    intro hx2
    subst x
    norm_num at hx
  have hxge3 : 3 ≤ x := by omega
  have hxm1_dvd : x - 1 ∣ 2 ^ s := by
    rw [← hprod]
    exact dvd_mul_right (x - 1) (x + 1)
  obtain ⟨a, _has, haeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hxm1_dvd
  have hxp1_dvd : x + 1 ∣ 2 ^ s := by
    rw [← hprod]
    exact dvd_mul_left (x + 1) (x - 1)
  obtain ⟨b, _hbs, hbeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hxp1_dvd
  have hxm1_ge2 : 2 ≤ x - 1 := by omega
  have ha_pos : 1 ≤ a := by
    by_contra hzero
    have ha0 : a = 0 := by omega
    subst a
    norm_num at haeq
    omega
  have hab : a < b := by
    have hpowlt : 2 ^ a < 2 ^ b := by
      rw [← haeq, ← hbeq]
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp hpowlt
  have hdiff : 2 ^ b = 2 ^ a + 2 := by
    rw [← hbeq, ← haeq]
    omega
  have ha1 : a = 1 := putnam_1976_a3_two_pow_diff_two_left ha_pos hab hdiff
  have hx3 : x = 3 := by
    have hxminus : x - 1 = 2 := by simpa [ha1] using haeq
    omega
  subst x
  have hs3 : s = 3 := by
    have hpow : 2 ^ s = 8 := by omega
    have hpow' : 2 ^ s = 2 ^ 3 := by simpa using hpow
    exact Nat.pow_right_injective (by norm_num : 2 ≤ (2 : ℕ)) hpow'
  exact ⟨rfl, hs3⟩

private lemma putnam_1976_a3_odd_sq_add_one_ne_two_pow {x r : ℕ} (hx : Odd x)
    (hr : 1 < r) : x ^ 2 + 1 ≠ 2 ^ r := by
  intro h
  have hInt : ((x : ℤ) ^ 2 + 1 : ℤ) = (2 : ℤ) ^ r := by
    exact_mod_cast h
  have hmod := congrArg (fun z : ℤ => z % 4) hInt
  try dsimp only at hmod
  have hxmod : ((x : ℤ) ^ 2 % 4) = 1 :=
    Int.sq_mod_four_eq_one_of_odd (by exact_mod_cast hx)
  have hr2 : 2 ≤ r := by omega
  have h4pow : (4 : ℤ) ∣ (2 : ℤ) ^ r := by
    change (2 : ℤ) ^ 2 ∣ (2 : ℤ) ^ r
    exact pow_dvd_pow (2 : ℤ) hr2
  have hpowmod : ((2 : ℤ) ^ r) % 4 = 0 := Int.dvd_iff_emod_eq_zero.mp h4pow
  rw [Int.add_emod, hxmod, hpowmod] at hmod
  norm_num at hmod

private lemma putnam_1976_a3_odd_exp_pow_eq_two_pow_add_one_false {p r s : ℕ}
    (hpprime : Nat.Prime p) (hpodd : Odd p) (hr : 1 < r) (hrodd : Odd r)
    (h : p ^ r = 2 ^ s + 1) : False := by
  have hsub : p ^ r - 1 = 2 ^ s := by
    rw [h, Nat.add_sub_cancel]
  have hdiv : p - 1 ∣ p ^ r - 1 := Nat.sub_one_dvd_pow_sub_one p r
  let d := (p ^ r - 1) / (p - 1)
  have hsum_mul : (∑ i ∈ Finset.range r, p ^ i) * (p - 1) = p ^ r - 1 := by
    exact geom_sum_mul_of_one_le hpprime.one_le r
  have hd_mul_nat : d * (p - 1) = p ^ r - 1 := by
    dsimp [d]
    exact Nat.div_mul_cancel hdiv
  have hfac_pos : 0 < p - 1 := Nat.sub_pos_of_lt hpprime.one_lt
  have hd_eq_sum : d = ∑ i ∈ Finset.range r, p ^ i := by
    apply Nat.eq_of_mul_eq_mul_right hfac_pos
    rw [hd_mul_nat, hsum_mul]
  have hd_odd : Odd d := by
    rw [hd_eq_sum]
    rw [Finset.odd_sum_iff_odd_card_odd]
    have hfilter : (Finset.range r).filter (fun i => Odd (p ^ i)) = Finset.range r := by
      apply Finset.filter_true_of_mem
      intro i _hi
      exact hpodd.pow
    rw [hfilter, Finset.card_range]
    exact hrodd
  have hdvd_sub : d ∣ p ^ r - 1 := by
    dsimp [d]
    exact Nat.div_dvd_of_dvd hdiv
  have hdvd : d ∣ 2 ^ s := by
    rwa [hsub] at hdvd_sub
  have hd1 : d = 1 := putnam_1976_a3_odd_dvd_two_pow_eq_one hd_odd hdvd
  have hdne1 : d ≠ 1 := by
    intro hd1'
    have hp_sub_eq : p ^ r - 1 = p - 1 := by
      rw [hd1'] at hd_mul_nat
      simpa using hd_mul_nat.symm
    have hpeq : p ^ r = p := by omega
    have hr1 : r = 1 := ((Nat.Prime.pow_eq_iff hpprime).mp hpeq).2
    omega
  exact hdne1 hd1

private lemma putnam_1976_a3_prime_power_eq_two_pow_add_one {p r s : ℕ}
    (hpprime : Nat.Prime p) (hr : 1 < r) (hs : 1 < s) (h : p ^ r = 2 ^ s + 1) :
    p = 3 ∧ r = 2 ∧ s = 3 := by
  have hpodd_pow : Odd (p ^ r) := by
    rw [h]
    exact (Even.pow_of_ne_zero (even_two : Even (2 : ℕ)) (by omega : s ≠ 0)).add_one
  have hpodd : Odd p := (Nat.odd_pow_iff (by omega : r ≠ 0)).mp hpodd_pow
  rcases Nat.even_or_odd r with hreven | hrodd
  · obtain ⟨t, ht⟩ := hreven
    have htpos : 0 < t := by omega
    have hsq : (p ^ t) ^ 2 = 2 ^ s + 1 := by
      rw [← h, ht]
      ring_nf
    obtain ⟨hpt3, hs3⟩ := putnam_1976_a3_odd_sq_eq_two_pow_add_one hpodd.pow hsq
    have hpoweq : p ^ t = 3 ^ 1 := by simpa using hpt3
    obtain ⟨hp3, ht1⟩ :=
      Nat.Prime.pow_inj' hpprime Nat.prime_three (ne_of_gt htpos) (by norm_num) hpoweq
    subst p
    subst t
    simp_all
  · exact False.elim
      (putnam_1976_a3_odd_exp_pow_eq_two_pow_add_one_false hpprime hpodd hr hrodd h)

private lemma putnam_1976_a3_odd_exp_power_add_one_eq_two_pow_false {q r s : ℕ}
    (hqprime : Nat.Prime q) (hqodd : Odd q) (hs : 1 < s) (hsodd : Odd s)
    (h : q ^ s + 1 = 2 ^ r) : False := by
  have hdiv : q + 1 ∣ q ^ s + 1 := by
    simpa using hsodd.nat_add_dvd_pow_add_pow q 1
  let d := (q ^ s + 1) / (q + 1)
  have hd_mul_nat : d * (q + 1) = q ^ s + 1 := by
    dsimp [d]
    exact Nat.div_mul_cancel hdiv
  have hgeom : putnam_1976_a3_altSum q s * ((q : ℤ) + 1) = (q : ℤ) ^ s + 1 := by
    unfold putnam_1976_a3_altSum
    have hg := geom_sum₂_mul (x := (q : ℤ)) (y := (-1 : ℤ)) s
    rw [Odd.neg_one_pow hsodd, sub_neg_eq_add, sub_neg_eq_add] at hg
    exact hg
  have hd_mul_int : (d : ℤ) * ((q : ℤ) + 1) = (q : ℤ) ^ s + 1 := by
    exact_mod_cast hd_mul_nat
  have hfac_ne : ((q : ℤ) + 1) ≠ 0 := by
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hqprime.pos
    omega
  have hd_eq_alt : (d : ℤ) = putnam_1976_a3_altSum q s := by
    apply mul_right_cancel₀ hfac_ne
    rw [hd_mul_int, hgeom]
  have hd_odd : Odd d := by
    apply putnam_1976_a3_odd_nat_of_int_cast_odd
    rw [hd_eq_alt]
    exact putnam_1976_a3_altSum_odd hqodd hsodd
  have hdvd_qpow : d ∣ q ^ s + 1 := by
    dsimp [d]
    exact Nat.div_dvd_of_dvd hdiv
  have hdvd : d ∣ 2 ^ r := by
    rwa [h] at hdvd_qpow
  have hd1 : d = 1 := putnam_1976_a3_odd_dvd_two_pow_eq_one hd_odd hdvd
  have hdne1 : d ≠ 1 := by
    intro hd1'
    have hqpow : q ^ s = q := by
      rw [hd1'] at hd_mul_nat
      omega
    have hs1 : s = 1 := ((Nat.Prime.pow_eq_iff hqprime).mp hqpow).2
    omega
  exact hdne1 hd1

private lemma putnam_1976_a3_odd_prime_power_add_one_eq_two_pow_false {q r s : ℕ}
    (hqprime : Nat.Prime q) (hqodd : Odd q) (hr : 1 < r) (hs : 1 < s)
    (h : q ^ s + 1 = 2 ^ r) : False := by
  rcases Nat.even_or_odd s with hseven | hsodd
  · obtain ⟨t, ht⟩ := hseven
    have hsq : (q ^ t) ^ 2 + 1 = 2 ^ r := by
      rw [← h, ht]
      ring_nf
    exact putnam_1976_a3_odd_sq_add_one_ne_two_pow hqodd.pow hr hsq
  · exact putnam_1976_a3_odd_exp_power_add_one_eq_two_pow_false hqprime hqodd hs hsodd h

private lemma putnam_1976_a3_positive_classification {p r q s : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : 1 < r) (hs : 1 < s)
    (h : p ^ r = q ^ s + 1) : p = 3 ∧ r = 2 ∧ q = 2 ∧ s = 3 := by
  by_cases hq2 : q = 2
  · subst q
    obtain ⟨hp3, hr2, hs3⟩ :=
      putnam_1976_a3_prime_power_eq_two_pow_add_one hp hr hs h
    exact ⟨hp3, hr2, rfl, hs3⟩
  · have hqodd : Odd q := hq.odd_of_ne_two hq2
    have hp_even_pow : Even (p ^ r) := by
      rw [h]
      exact hqodd.pow.add_one
    have hpeven : Even p := (Nat.even_pow' (by omega : r ≠ 0)).mp hp_even_pow
    have hp2 : p = 2 := hp.even_iff.mp hpeven
    subst p
    exact False.elim
      (putnam_1976_a3_odd_prime_power_add_one_eq_two_pow_false hq hqodd hr hs h.symm)

private lemma putnam_1976_a3_classification {p r q s : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : 1 < r) (hs : 1 < s)
    (habs : |(p ^ r : ℤ) - q ^ s| = 1) :
    (p = 3 ∧ r = 2 ∧ q = 2 ∧ s = 3) ∨
      (p = 2 ∧ r = 3 ∧ q = 3 ∧ s = 2) := by
  have hcases : p ^ r = q ^ s + 1 ∨ q ^ s = p ^ r + 1 := by
    have hsign := (abs_eq (show (0 : ℤ) ≤ 1 by norm_num)).mp habs
    rcases hsign with hpos | hneg
    · left
      have hpos' : ((p ^ r : ℕ) : ℤ) - ((q ^ s : ℕ) : ℤ) = 1 := by
        norm_num at hpos ⊢
        exact hpos
      have h' : ((p ^ r : ℕ) : ℤ) = ((q ^ s : ℕ) : ℤ) + 1 := by omega
      exact_mod_cast h'
    · right
      have hneg' : ((p ^ r : ℕ) : ℤ) - ((q ^ s : ℕ) : ℤ) = -1 := by
        norm_num at hneg ⊢
        exact hneg
      have h' : ((q ^ s : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) + 1 := by omega
      exact_mod_cast h'
  rcases hcases with hpos | hneg
  · left
    exact putnam_1976_a3_positive_classification hp hq hr hs hpos
  · right
    obtain ⟨hq3, hs2, hp2, hr3⟩ :=
      putnam_1976_a3_positive_classification hq hp hs hr hneg
    exact ⟨hp2, hr3, hq3, hs2⟩

/--
Find all integer solutions $(p, r, q, s)$ of the equation $|p^r - q^s| = 1$, where $p$ and $q$ are prime and $r$ and $s$ are greater than $1$.
-/
theorem putnam_1976_a3
: {(p, r, q, s) : ℕ × ℕ × ℕ × ℕ | Nat.Prime p ∧ Nat.Prime q ∧ r > 1 ∧ s > 1 ∧ |(p^r : ℤ) - q^s| = 1} = putnam_1976_a3_solution :=
by
  ext x
  constructor
  · intro hx
    rcases x with ⟨p, r, q, s⟩
    rcases hx with ⟨hp, hq, hr, hs, habs⟩
    rcases putnam_1976_a3_classification hp hq hr hs habs with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp [putnam_1976_a3_solution]
  · intro hx
    rcases x with ⟨p, r, q, s⟩
    simp [putnam_1976_a3_solution] at hx ⊢
    rcases hx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num
