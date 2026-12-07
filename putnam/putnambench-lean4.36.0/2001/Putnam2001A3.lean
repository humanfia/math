import Mathlib

open Topology Filter Polynomial Set

abbrev putnam_2001_a3_solution : Set ℤ :=
  {m : ℤ | ∃ k : ℤ, k ^ 2 = m ∨ 2 * k ^ 2 = m}
-- {m : ℤ | ∃ k : ℤ, k^2 = m ∨ 2*k^2 = m}

private noncomputable abbrev putnam_2001_a3_poly (m : ℤ) : Polynomial ℤ :=
  monomial 4 (1 : ℤ) + monomial 2 (-(2 * m + 4)) + monomial 0 ((m - 2) ^ 2)

private lemma putnam_2001_a3_poly_eq_expr (m : ℤ) :
    putnam_2001_a3_poly m =
      X ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2) := by
  rw [putnam_2001_a3_poly]
  rw [← C_mul_X_pow_eq_monomial (a := (1 : ℤ)) (n := 4)]
  rw [← C_mul_X_pow_eq_monomial (a := (-(2 * m + 4) : ℤ)) (n := 2)]
  rw [← C_mul_X_pow_eq_monomial (a := ((m - 2) ^ 2 : ℤ)) (n := 0)]
  simp
  ring

private lemma putnam_2001_a3_poly_coeff_of_gt_four (m : ℤ) {n : ℕ}
    (hn : 4 < n) : (putnam_2001_a3_poly m).coeff n = 0 := by
  rw [putnam_2001_a3_poly, coeff_add, coeff_add]
  simp only [coeff_monomial]
  simp [show 4 ≠ n by omega, show 2 ≠ n by omega, show 0 ≠ n by omega]

private lemma putnam_2001_a3_poly_natDegree (m : ℤ) :
    (putnam_2001_a3_poly m).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact putnam_2001_a3_poly_coeff_of_gt_four m hn
  · rw [putnam_2001_a3_poly, coeff_add, coeff_add]
    simp only [coeff_monomial]
    norm_num

private lemma putnam_2001_a3_poly_monic (m : ℤ) :
    (putnam_2001_a3_poly m).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact putnam_2001_a3_poly_coeff_of_gt_four m hn
  · rw [putnam_2001_a3_poly, coeff_add, coeff_add]
    simp only [coeff_monomial]
    norm_num

private lemma putnam_2001_a3_poly_coeff_zero (m : ℤ) :
    (putnam_2001_a3_poly m).coeff 0 = (m - 2) ^ 2 := by
  rw [putnam_2001_a3_poly, coeff_add, coeff_add]
  simp only [coeff_monomial]
  norm_num

private lemma putnam_2001_a3_poly_coeff_one (m : ℤ) :
    (putnam_2001_a3_poly m).coeff 1 = 0 := by
  rw [putnam_2001_a3_poly, coeff_add, coeff_add]
  simp only [coeff_monomial]
  norm_num

private lemma putnam_2001_a3_poly_coeff_two (m : ℤ) :
    (putnam_2001_a3_poly m).coeff 2 = -(2 * m + 4) := by
  rw [putnam_2001_a3_poly, coeff_add, coeff_add]
  simp only [coeff_monomial]
  norm_num

private lemma putnam_2001_a3_poly_coeff_three (m : ℤ) :
    (putnam_2001_a3_poly m).coeff 3 = 0 := by
  rw [putnam_2001_a3_poly, coeff_add, coeff_add]
  simp only [coeff_monomial]
  norm_num

private lemma putnam_2001_a3_poly_eval_eq (m z : ℤ) :
    (putnam_2001_a3_poly m).eval z =
      z ^ 4 - (2 * m + 4) * z ^ 2 + (m - 2) ^ 2 := by
  rw [putnam_2001_a3_poly]
  simp [eval_monomial]
  ring

private lemma putnam_2001_a3_natDegree_pos_of_nonconstant {f : Polynomial ℤ}
    (h : ∃ n ∈ Ici (1 : ℕ), f.coeff n ≠ 0) : 0 < f.natDegree := by
  rcases h with ⟨n, hn, hcoeff⟩
  exact lt_of_lt_of_le hn (le_natDegree_of_ne_zero hcoeff)

private lemma putnam_2001_a3_int_sq_eq_two_mul_sq_zero {a b : ℤ}
    (h : a ^ 2 = 2 * b ^ 2) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    have ha2 : a ^ 2 = 0 := by nlinarith
    exact ⟨sq_eq_zero_iff.mp ha2, rfl⟩
  · have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hrat : ((a : ℚ) / (b : ℚ)) ^ 2 = 2 := by
      field_simp [hbq]
      have hcast : ((a ^ 2 : ℤ) : ℚ) = ((2 * b ^ 2 : ℤ) : ℚ) := by
        exact_mod_cast h
      norm_num at hcast ⊢
      nlinarith
    have hsq : IsSquare (2 : ℚ) := by
      rw [isSquare_iff_exists_sq]
      exact ⟨(a : ℚ) / (b : ℚ), hrat.symm⟩
    have hnot : ¬ IsSquare (2 : ℚ) := by
      have hirr : Irrational (Real.sqrt ((2 : ℚ) : ℝ)) := by
        simpa using irrational_sqrt_two
      exact (irrational_sqrt_ratCast_iff_of_nonneg
        (show 0 ≤ (2 : ℚ) by norm_num)).mp hirr
    exact (hnot hsq).elim

private lemma putnam_2001_a3_exists_sq_of_sq_eq_four_mul {a m : ℤ}
    (h : a ^ 2 = 4 * m) : ∃ k : ℤ, k ^ 2 = m := by
  have hdiv : (2 : ℤ) ∣ a := by
    apply Int.Prime.dvd_pow' (p := 2) (k := 2) Nat.prime_two
    rw [h]
    exact ⟨2 * m, by ring⟩
  rcases hdiv with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  nlinarith

private lemma putnam_2001_a3_exists_two_sq_of_sq_eq_thirtytwo_mul {s m : ℤ}
    (h : s ^ 2 = 32 * m) : ∃ k : ℤ, 2 * k ^ 2 = m := by
  have hs_div : (2 : ℤ) ∣ s := by
    apply Int.Prime.dvd_pow' (p := 2) (k := 2) Nat.prime_two
    rw [h]
    exact ⟨16 * m, by ring⟩
  rcases hs_div with ⟨t, rfl⟩
  have ht_sq : t ^ 2 = 8 * m := by nlinarith
  have ht_div : (2 : ℤ) ∣ t := by
    apply Int.Prime.dvd_pow' (p := 2) (k := 2) Nat.prime_two
    rw [ht_sq]
    exact ⟨4 * m, by ring⟩
  rcases ht_div with ⟨u, rfl⟩
  have hu_sq : u ^ 2 = 2 * m := by nlinarith
  have hu_div : (2 : ℤ) ∣ u := by
    apply Int.Prime.dvd_pow' (p := 2) (k := 2) Nat.prime_two
    rw [hu_sq]
    exact ⟨m, rfl⟩
  rcases hu_div with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  nlinarith

private lemma putnam_2001_a3_exists_monic_small_dvd {m : ℤ} {a b : Polynomial ℤ}
    (hab : putnam_2001_a3_poly m = a * b)
    (ha_non : ∃ n ∈ Ici (1 : ℕ), a.coeff n ≠ 0)
    (hb_non : ∃ n ∈ Ici (1 : ℕ), b.coeff n ≠ 0) :
    ∃ q : Polynomial ℤ, q.Monic ∧ q ∣ putnam_2001_a3_poly m ∧
      (q.natDegree = 1 ∨ q.natDegree = 2) := by
  have ha_pos : 0 < a.natDegree := putnam_2001_a3_natDegree_pos_of_nonconstant ha_non
  have hb_pos : 0 < b.natDegree := putnam_2001_a3_natDegree_pos_of_nonconstant hb_non
  have hprodmonic : (a * b).Monic := by
    simpa [hab] using putnam_2001_a3_poly_monic m
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    have hlc0 : (a * b).leadingCoeff = 1 := hprodmonic
    simpa [leadingCoeff_mul] using hlc0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hlc with hlead | hlead
  · rcases hlead with ⟨hla, hlb⟩
    have hamonic : a.Monic := hla
    have hbmonic : b.Monic := hlb
    have hsum : a.natDegree + b.natDegree = 4 := by
      have hdegprod := hamonic.natDegree_mul hbmonic
      rw [← hab, putnam_2001_a3_poly_natDegree] at hdegprod
      omega
    by_cases ha_le : a.natDegree ≤ 2
    · refine ⟨a, hamonic, ⟨b, hab⟩, ?_⟩
      omega
    · have hb_le : b.natDegree ≤ 2 := by omega
      refine ⟨b, hbmonic, ⟨a, ?_⟩, ?_⟩
      · rw [hab, mul_comm]
      · omega
  · rcases hlead with ⟨hla, hlb⟩
    have hnegprod : putnam_2001_a3_poly m = (-a) * (-b) := by
      rw [hab]
      ring
    have hamonic : (-a).Monic := by
      rw [Monic, leadingCoeff_neg, hla]
      norm_num
    have hbmonic : (-b).Monic := by
      rw [Monic, leadingCoeff_neg, hlb]
      norm_num
    have hsum : (-a).natDegree + (-b).natDegree = 4 := by
      have hdegprod := hamonic.natDegree_mul hbmonic
      rw [← hnegprod, putnam_2001_a3_poly_natDegree] at hdegprod
      omega
    have hneg_a_pos : 0 < (-a).natDegree := by
      simpa [natDegree_neg] using ha_pos
    have hneg_b_pos : 0 < (-b).natDegree := by
      simpa [natDegree_neg] using hb_pos
    by_cases ha_le : (-a).natDegree ≤ 2
    · refine ⟨-a, hamonic, ⟨-b, hnegprod⟩, ?_⟩
      omega
    · have hb_le : (-b).natDegree ≤ 2 := by omega
      refine ⟨-b, hbmonic, ⟨-a, ?_⟩, ?_⟩
      · rw [hnegprod, mul_comm]
      · omega

private lemma putnam_2001_a3_linear_branch {m : ℤ} {q : Polynomial ℤ}
    (hqmonic : q.Monic) (hqdeg : q.natDegree = 1)
    (hdiv : q ∣ putnam_2001_a3_poly m) :
    ∃ k : ℤ, k ^ 2 = m ∨ 2 * k ^ 2 = m := by
  set c : ℤ := q.coeff 0
  have hqform : q = X + C c := by
    simpa [c] using hqmonic.eq_X_add_C hqdeg
  have hlin_dvd : X - C (-c) ∣ putnam_2001_a3_poly m := by
    simpa [hqform, sub_neg_eq_add] using hdiv
  have hroot : (putnam_2001_a3_poly m).IsRoot (-c) := (dvd_iff_isRoot).mp hlin_dvd
  have heval0 : (putnam_2001_a3_poly m).eval (-c) = 0 := hroot
  have heq : c ^ 4 - (2 * m + 4) * c ^ 2 + (m - 2) ^ 2 = 0 := by
    have htmp := heval0
    rw [putnam_2001_a3_poly_eval_eq] at htmp
    ring_nf at htmp ⊢
    exact htmp
  have htwo : (m - (-c) ^ 2 - 2) ^ 2 = 2 * (2 * (-c)) ^ 2 := by nlinarith
  have hz : 2 * (-c) = 0 := (putnam_2001_a3_int_sq_eq_two_mul_sq_zero htwo).2
  have hc0 : c = 0 := by nlinarith
  have hm2 : m = 2 := by
    have heq0 := heq
    rw [hc0] at heq0
    norm_num at heq0
    exact sub_eq_zero.mp heq0
  refine ⟨1, Or.inr ?_⟩
  nlinarith

private lemma putnam_2001_a3_quadratic_branch {m : ℤ} {q : Polynomial ℤ}
    (hqmonic : q.Monic) (hqdeg : q.natDegree = 2)
    (hdiv : q ∣ putnam_2001_a3_poly m) :
    ∃ k : ℤ, k ^ 2 = m ∨ 2 * k ^ 2 = m := by
  rcases hdiv with ⟨r, hqr⟩
  have hpmonic : (putnam_2001_a3_poly m).Monic := putnam_2001_a3_poly_monic m
  have hprodmonic : (q * r).Monic := by simpa [hqr] using hpmonic
  have hrmonic : r.Monic := hqmonic.of_mul_monic_left hprodmonic
  have hpdeg : (putnam_2001_a3_poly m).natDegree = 4 :=
    putnam_2001_a3_poly_natDegree m
  have hrdeg : r.natDegree = 2 := by
    have hdegprod := hqmonic.natDegree_mul hrmonic
    rw [← hqr, hpdeg, hqdeg] at hdegprod
    omega
  have hq2 : q.coeff 2 = 1 := by simpa [hqdeg] using hqmonic.coeff_natDegree
  have hr2 : r.coeff 2 = 1 := by simpa [hrdeg] using hrmonic.coeff_natDegree
  have hq3 : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hr3 : r.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  set A : ℤ := q.coeff 1
  set B : ℤ := q.coeff 0
  set Cc : ℤ := r.coeff 1
  set D : ℤ := r.coeff 0
  have h3 : A + Cc = 0 := by
    have hc := congr_arg (fun f : Polynomial ℤ => f.coeff 3) hqr
    change (putnam_2001_a3_poly m).coeff 3 = (q * r).coeff 3 at hc
    rw [putnam_2001_a3_poly_coeff_three] at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    norm_num [Finset.sum_range_succ, hq2, hr2, hq3, hr3, A, Cc] at hc
    exact hc.symm
  have h1 : B * Cc + A * D = 0 := by
    have hc := congr_arg (fun f : Polynomial ℤ => f.coeff 1) hqr
    change (putnam_2001_a3_poly m).coeff 1 = (q * r).coeff 1 at hc
    rw [putnam_2001_a3_poly_coeff_one] at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    norm_num [Finset.sum_range_succ, A, B, Cc, D] at hc
    exact hc.symm
  have h2 : B + A * Cc + D = -(2 * m + 4) := by
    have hc := congr_arg (fun f : Polynomial ℤ => f.coeff 2) hqr
    change (putnam_2001_a3_poly m).coeff 2 = (q * r).coeff 2 at hc
    rw [putnam_2001_a3_poly_coeff_two] at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    norm_num [Finset.sum_range_succ, hq2, hr2, A, B, Cc, D] at hc
    linarith
  have h0 : B * D = (m - 2) ^ 2 := by
    have hc := congr_arg (fun f : Polynomial ℤ => f.coeff 0) hqr
    change (putnam_2001_a3_poly m).coeff 0 = (q * r).coeff 0 at hc
    rw [putnam_2001_a3_poly_coeff_zero] at hc
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    norm_num [Finset.sum_range_succ, B, D] at hc
    exact hc.symm
  have hC : Cc = -A := by linarith
  rw [hC] at h1 h2
  have hAD : A * (D - B) = 0 := by nlinarith [h1]
  have hsum : B + D - A ^ 2 = -(2 * m + 4) := by nlinarith [h2]
  rcases eq_or_ne A 0 with hA0 | hAne
  · have hsum0 : B + D = -(2 * m + 4) := by nlinarith [hsum, hA0]
    have hdisc : (B - D) ^ 2 = 32 * m := by
      ring_nf at hsum0 h0 ⊢
      nlinarith
    rcases putnam_2001_a3_exists_two_sq_of_sq_eq_thirtytwo_mul hdisc with ⟨k, hk⟩
    exact ⟨k, Or.inr hk⟩
  · have hDB : D = B := by
      have : D - B = 0 := (mul_eq_zero.mp hAD).resolve_left hAne
      linarith
    have hBsq : B ^ 2 = (m - 2) ^ 2 := by
      have h0' := h0
      rw [hDB] at h0'
      simpa [pow_two] using h0'
    have hBor : B = m - 2 ∨ B = -(m - 2) := by
      exact eq_or_eq_neg_of_sq_eq_sq B (m - 2) hBsq
    have hsumB : B + B - A ^ 2 = -(2 * m + 4) := by nlinarith [hsum, hDB]
    rcases hBor with hB | hB
    · have hsumB' := hsumB
      rw [hB] at hsumB'
      have hAsq : A ^ 2 = 4 * m := by nlinarith only [hsumB']
      rcases putnam_2001_a3_exists_sq_of_sq_eq_four_mul hAsq with ⟨k, hk⟩
      exact ⟨k, Or.inl hk⟩
    · have hsumB' := hsumB
      rw [hB] at hsumB'
      have hAsq8 : A ^ 2 = 8 := by nlinarith only [hsumB']
      have hbad : (2 : ℤ) = 0 :=
        (putnam_2001_a3_int_sq_eq_two_mul_sq_zero (a := A) (b := 2)
          (by nlinarith only [hAsq8])).2
      norm_num at hbad

/--
For each integer $m$, consider the polynomial
\[P_m(x)=x^4-(2m+4)x^2+(m-2)^2.\] For what values of $m$ is $P_m(x)$
the product of two non-constant polynomials with integer coefficients?
-/
theorem putnam_2001_a3
(P : ℤ → Polynomial ℤ)
(hP : P = fun m : ℤ => (Polynomial.X)^4 - (Polynomial.C (2*m + 4))*(Polynomial.X)^2 + Polynomial.C ((m - 2)^2))
: {m : ℤ | ∃ a b, P m = a * b ∧
(∃ n ∈ Ici 1, a.coeff n ≠ 0) ∧ (∃ n ∈ Ici 1, b.coeff n ≠ 0)} = putnam_2001_a3_solution :=
by
  subst P
  ext m
  constructor
  · rintro ⟨a, b, hfac, ha_non, hb_non⟩
    have hfac_poly : putnam_2001_a3_poly m = a * b := by
      rw [putnam_2001_a3_poly_eq_expr]
      exact hfac
    rcases putnam_2001_a3_exists_monic_small_dvd hfac_poly ha_non hb_non with
      ⟨q, hqmonic, hqdvd, hqdeg | hqdeg⟩
    · exact putnam_2001_a3_linear_branch hqmonic hqdeg hqdvd
    · exact putnam_2001_a3_quadratic_branch hqmonic hqdeg hqdvd
  · rintro ⟨k, hk | hk⟩
    · refine ⟨X ^ 2 + C (2 * k) * X + C (k ^ 2 - 2),
        X ^ 2 - C (2 * k) * X + C (k ^ 2 - 2), ?_, ?_, ?_⟩
      · rw [← hk]
        ring_nf
        simp
        ring_nf
      · refine ⟨2, by simp, ?_⟩
        rw [coeff_add, coeff_add]
        simp only [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      · refine ⟨2, by simp, ?_⟩
        rw [coeff_add, coeff_sub]
        simp only [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
    · refine ⟨X ^ 2 - C (2 * k ^ 2 + 2 + 4 * k),
        X ^ 2 - C (2 * k ^ 2 + 2 - 4 * k), ?_, ?_, ?_⟩
      · rw [← hk]
        ring_nf
        simp
        ring_nf
      · refine ⟨2, by simp, ?_⟩
        rw [coeff_sub]
        simp only [coeff_X_pow, coeff_C]
        norm_num
      · refine ⟨2, by simp, ?_⟩
        rw [coeff_sub]
        simp only [coeff_X_pow, coeff_C]
        norm_num
