import Mathlib

open EuclideanGeometry
open Polynomial

private lemma putnam_1965_a2_coeff_aux (m r : ℕ) :
    (((1 : ℚ[X]) - X) * (1 + X)^m).coeff r =
      (Nat.choose m r : ℚ) - (if r = 0 then 0 else Nat.choose m (r - 1)) := by
  have hmul : ((1 : ℚ[X]) - X) * (1 + X)^m = (1 + X)^m - X * (1 + X)^m := by
    ring
  rw [hmul]
  cases r with
  | zero =>
      simp
      rw [add_comm]
      simp [coeff_X_add_one_pow]
  | succ s =>
      rw [coeff_sub]
      simp only [coeff_X_mul]
      rw [show ((1 + X : ℚ[X]) ^ m).coeff (s + 1) = (Nat.choose m (s + 1) : ℚ) by
        rw [add_comm]
        simp [coeff_X_add_one_pow]]
      rw [show ((1 + X : ℚ[X]) ^ m).coeff s = (Nat.choose m s : ℚ) by
        rw [add_comm]
        simp [coeff_X_add_one_pow]]
      simp

private lemma putnam_1965_a2_term_coeff_aux (m r : ℕ) (hr : r ≤ m / 2) :
    (((m + 1 - 2 * r) * Nat.choose (m + 1) r : ℚ) / (m + 1)) =
      (((1 : ℚ[X]) - X) * (1 + X)^m).coeff r := by
  rw [putnam_1965_a2_coeff_aux]
  have hden : ((m + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero m)
  by_cases hr0 : r = 0
  · subst r
    simp [Nat.choose_zero_right]
    simpa [Nat.cast_add, Nat.cast_one] using hden
  · have hr_le_mp1 : r ≤ m + 1 := by omega
    have hsub_cast : ((m + 1 - r : ℕ) : ℚ) = (m : ℚ) + 1 - r := by
      rw [Nat.cast_sub hr_le_mp1]
      norm_num
    have hA_nat := Nat.choose_mul_succ_eq m r
    have hA :
        ((Nat.choose (m + 1) r : ℚ) * (m + 1 - r)) / (m + 1) =
          (Nat.choose m r : ℚ) := by
      have hc :
          ((Nat.choose m r * (m + 1) : ℕ) : ℚ) =
            ((Nat.choose (m + 1) r * (m + 1 - r) : ℕ) : ℚ) := by
        exact_mod_cast hA_nat
      rw [Nat.cast_mul, Nat.cast_mul] at hc
      have hc' :
          (Nat.choose m r : ℚ) * ((m : ℚ) + 1) =
            (Nat.choose (m + 1) r : ℚ) * ((m : ℚ) + 1 - r) := by
        simpa [hsub_cast, Nat.cast_add, Nat.cast_one] using hc
      field_simp [hden]
      nlinarith
    have hB_nat := Nat.add_one_mul_choose_eq m (r - 1)
    have hB :
        ((Nat.choose (m + 1) r : ℚ) * r) / (m + 1) =
          (Nat.choose m (r - 1) : ℚ) := by
      have hrsub : r - 1 + 1 = r := by omega
      have hc0 :
          (m + 1) * Nat.choose m (r - 1) = Nat.choose (m + 1) r * r := by
        simpa [hrsub] using hB_nat
      have hc :
          (((m + 1) * Nat.choose m (r - 1) : ℕ) : ℚ) =
            ((Nat.choose (m + 1) r * r : ℕ) : ℚ) := by
        exact_mod_cast hc0
      rw [Nat.cast_mul, Nat.cast_mul] at hc
      have hc' :
          ((m : ℚ) + 1) * (Nat.choose m (r - 1) : ℚ) =
            (Nat.choose (m + 1) r : ℚ) * r := by
        simpa [Nat.cast_add, Nat.cast_one] using hc
      field_simp [hden]
      nlinarith
    have hcalc :
        (((m + 1 - 2 * r) * Nat.choose (m + 1) r : ℚ) / (m + 1)) =
          ((Nat.choose (m + 1) r : ℚ) * (m + 1 - r)) / (m + 1) -
            ((Nat.choose (m + 1) r : ℚ) * r) / (m + 1) := by
      field_simp [hden]
      ring
    rw [hcalc, hA, hB]
    simp [hr0]

private lemma putnam_1965_a2_term_coeff_aux_rat (m r : ℕ) (hr : r ≤ m / 2) :
    (((m + 1 : ℚ) - 2 * r) * Nat.choose (m + 1) r / (m + 1)) =
      (((1 : ℚ[X]) - X) * (1 + X)^m).coeff r := by
  have h := putnam_1965_a2_term_coeff_aux m r hr
  have h2r : 2 * r ≤ m + 1 := by omega
  have hcast : ((m + 1 - 2 * r : ℕ) : ℚ) = (m + 1 : ℚ) - 2 * r := by
    rw [Nat.cast_sub h2r]
    norm_num
  simpa [hcast, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h

private lemma putnam_1965_a2_coeff_antipal (m r : ℕ) (hr : r ≤ m + 1) :
    ((((1 : ℚ[X]) - X) * (1 + X)^m).coeff (m + 1 - r)) =
      - ((((1 : ℚ[X]) - X) * (1 + X)^m).coeff r) := by
  rw [putnam_1965_a2_coeff_aux, putnam_1965_a2_coeff_aux]
  by_cases hr0 : r = 0
  · subst r
    simp [Nat.choose_self]
  · by_cases hrmax : r = m + 1
    · subst r
      simp [Nat.choose_self]
    · have hrle_m : r ≤ m := by omega
      have hk_ne_zero : m + 1 - r ≠ 0 := by omega
      have hsub : m + 1 - r - 1 = m - r := by omega
      have hsym1 : Nat.choose m (m + 1 - r) = Nat.choose m (r - 1) := by
        exact Nat.choose_symm_of_eq_add
          (by omega : m = (m + 1 - r) + (r - 1))
      have hsym2 : Nat.choose m (m + 1 - r - 1) = Nat.choose m r := by
        rw [hsub]
        exact Nat.choose_symm hrle_m
      simp [hr0, hk_ne_zero, hsym1, hsym2]

private lemma putnam_1965_a2_half_full_odd (f : ℕ → ℚ) (m : ℕ)
    (hsym : ∀ r ≤ 2 * m + 1, f ((2 * m + 1) - r) = - f r) :
    (∑ r ∈ Finset.range (2 * m + 2), (f r)^2) =
      2 * ∑ r ∈ Finset.range (m + 1), (f r)^2 := by
  rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega]
  rw [Finset.sum_range_add]
  have hupper :
      (∑ x ∈ Finset.range (m + 1), (f (m + 1 + x)) ^ 2) =
        ∑ x ∈ Finset.range (m + 1), (f x)^2 := by
    calc
      (∑ x ∈ Finset.range (m + 1), (f (m + 1 + x)) ^ 2)
          = ∑ x ∈ Finset.range (m + 1), (f (m - x))^2 := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxle : x ≤ m := by simpa [Nat.lt_succ_iff] using hx
            have harg : 2 * m + 1 - (m + 1 + x) = m - x := by omega
            have hs := hsym (m + 1 + x) (by omega)
            rw [harg] at hs
            rw [hs]
            ring
      _ = ∑ x ∈ Finset.range (m + 1), (f x)^2 := by
            simpa using (Finset.sum_range_reflect (fun x => (f x)^2) (m + 1))
  rw [hupper]
  ring

private lemma putnam_1965_a2_half_full_even (f : ℕ → ℚ) (m : ℕ)
    (hsym : ∀ r ≤ 2 * m + 2, f ((2 * m + 2) - r) = - f r) :
    (∑ r ∈ Finset.range (2 * m + 3), (f r)^2) =
      2 * ∑ r ∈ Finset.range (m + 1), (f r)^2 := by
  rw [show 2 * m + 3 = (m + 1) + (m + 2) by omega]
  rw [Finset.sum_range_add]
  have hmid : f (m + 1) = 0 := by
    have hs := hsym (m + 1) (by omega)
    have harg : 2 * m + 2 - (m + 1) = m + 1 := by omega
    rw [harg] at hs
    linarith
  have hupper :
      (∑ x ∈ Finset.range (m + 2), (f (m + 1 + x)) ^ 2) =
        ∑ x ∈ Finset.range (m + 1), (f x)^2 := by
    rw [Finset.sum_range_succ']
    simp [hmid]
    calc
      (∑ x ∈ Finset.range (m + 1), (f (m + 1 + (x + 1))) ^ 2)
          = ∑ x ∈ Finset.range (m + 1), (f (m - x))^2 := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            have hxle : x ≤ m := by simpa [Nat.lt_succ_iff] using hx
            have harg : 2 * m + 2 - (m + 1 + (x + 1)) = m - x := by omega
            have hs := hsym (m + 1 + (x + 1)) (by omega)
            rw [harg] at hs
            rw [hs]
            ring
      _ = ∑ x ∈ Finset.range (m + 1), (f x)^2 := by
            simpa using (Finset.sum_range_reflect (fun x => (f x)^2) (m + 1))
  rw [hupper]
  ring

private lemma putnam_1965_a2_full_sq_as_coeff (m : ℕ) :
    (∑ r ∈ Finset.range (m + 2),
      ((((1 : ℚ[X]) - X) * (1 + X)^m).coeff r)^2) =
      - (((((1 : ℚ[X]) - X) * (1 + X)^m) *
        (((1 : ℚ[X]) - X) * (1 + X)^m)).coeff (m + 1)) := by
  let p : ℚ[X] := ((1 : ℚ[X]) - X) * (1 + X)^m
  have hcoeff :
      (p * p).coeff (m + 1) =
        ∑ r ∈ Finset.range (m + 2), p.coeff r * p.coeff (m + 1 - r) := by
    rw [Polynomial.coeff_mul]
    simpa [Nat.succ_eq_add_one] using
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => p.coeff i * p.coeff j) (m + 1))
  rw [hcoeff]
  simp only [p]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hrle : r ≤ m + 1 := by simpa [Nat.lt_succ_iff] using hr
  rw [putnam_1965_a2_coeff_antipal m r hrle]
  ring

private lemma putnam_1965_a2_coeff_square_expansion_pos (m : ℕ) (hm : 0 < m) :
    -(((((1 : ℚ[X]) - X)^2 * (1 + X)^(2 * m))).coeff (m + 1)) =
      (2 * Nat.choose (2 * m) m : ℚ) -
        (Nat.choose (2 * m) (m + 1) : ℚ) - Nat.choose (2 * m) (m - 1) := by
  let q : ℚ[X] := (1 + X)^(2 * m)
  have hpoly :
      (((1 : ℚ[X]) - X)^2 * q) = q - (2 : ℚ[X]) * (X * q) + X^2 * q := by
    ring_nf
  change -(((((1 : ℚ[X]) - X)^2 * q).coeff (m + 1))) = _
  rw [hpoly]
  rw [coeff_add, coeff_sub]
  have hq1 : q.coeff (m + 1) = (Nat.choose (2 * m) (m + 1) : ℚ) := by
    dsimp [q]
    rw [add_comm]
    simp [coeff_X_add_one_pow]
  have hqm : q.coeff m = (Nat.choose (2 * m) m : ℚ) := by
    dsimp [q]
    rw [add_comm]
    simp [coeff_X_add_one_pow]
  have hqm1 : (X^2 * q).coeff (m + 1) = (Nat.choose (2 * m) (m - 1) : ℚ) := by
    have hidx : m + 1 = (m - 1) + 2 := by omega
    rw [hidx, coeff_X_pow_mul]
    dsimp [q]
    rw [add_comm]
    simp [coeff_X_add_one_pow]
  have htwo :
      ((2 : ℚ[X]) * (X * q)).coeff (m + 1) =
        2 * (Nat.choose (2 * m) m : ℚ) := by
    simp [coeff_X_mul, hqm]
  rw [hq1, htwo, hqm1]
  ring

private lemma putnam_1965_a2_central_coeff_reduce (m : ℕ) (hm : 0 < m) :
    (2 * Nat.choose (2 * m) m : ℚ) -
        (Nat.choose (2 * m) (m + 1) : ℚ) - Nat.choose (2 * m) (m - 1) =
      (2 * Nat.choose (2 * m) m : ℚ) / (m + 1) := by
  have hsym : Nat.choose (2 * m) (m - 1) = Nat.choose (2 * m) (m + 1) := by
    exact Nat.choose_symm_of_eq_add (by omega : 2 * m = (m - 1) + (m + 1))
  have hden : ((m + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero m)
  have hchoose_nat := Nat.choose_succ_right_eq (2 * m) m
  have hchoose :
      (Nat.choose (2 * m) (m + 1) : ℚ) * (m + 1) =
        (Nat.choose (2 * m) m : ℚ) * m := by
    have hc :
        ((Nat.choose (2 * m) (m + 1) * (m + 1) : ℕ) : ℚ) =
          ((Nat.choose (2 * m) m * ((2 * m) - m) : ℕ) : ℚ) := by
      exact_mod_cast hchoose_nat
    rw [Nat.cast_mul, Nat.cast_mul] at hc
    have hsub : (2 * m - m : ℕ) = m := by omega
    simpa [hsub, Nat.cast_add, Nat.cast_one] using hc
  rw [hsym]
  field_simp [hden]
  nlinarith

private lemma putnam_1965_a2_full_sq_closed (m : ℕ) :
    (∑ r ∈ Finset.range (m + 2),
      ((((1 : ℚ[X]) - X) * (1 + X)^m).coeff r)^2) =
      (2 * Nat.choose (2 * m) m : ℚ) / (m + 1) := by
  by_cases hm : m = 0
  · subst m
    norm_num [Finset.sum_range_succ, coeff_sub, coeff_X, coeff_one]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [putnam_1965_a2_full_sq_as_coeff]
    have hp2 :
        (((((1 : ℚ[X]) - X) * (1 + X)^m) *
            (((1 : ℚ[X]) - X) * (1 + X)^m))) =
          (((1 : ℚ[X]) - X)^2 * (1 + X)^(2 * m)) := by
      ring_nf
    rw [hp2, putnam_1965_a2_coeff_square_expansion_pos m hmpos,
      putnam_1965_a2_central_coeff_reduce m hmpos]

private lemma putnam_1965_a2_half_sq_closed (m : ℕ) :
    (∑ r ∈ Finset.range (m / 2 + 1),
      ((((1 : ℚ[X]) - X) * (1 + X)^m).coeff r)^2) =
      (Nat.choose (2 * m) m : ℚ) / (m + 1) := by
  rcases Nat.even_or_odd m with ⟨a, ha⟩ | ⟨a, ha⟩
  · subst m
    have hfull := putnam_1965_a2_full_sq_closed (a + a)
    have hsym : ∀ r ≤ 2 * a + 1,
        ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff ((2 * a + 1) - r)) =
          - ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff r) := by
      intro r hr
      simpa [two_mul] using putnam_1965_a2_coeff_antipal (a + a) r (by omega)
    have hsraw := putnam_1965_a2_half_full_odd
      (fun r => ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff r)) a hsym
    have hs :
        (∑ r ∈ Finset.range ((a + a) + 2),
          ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff r)^2) =
          2 * ∑ r ∈ Finset.range (a + 1),
            ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff r)^2 := by
      simpa [two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsraw
    rw [hs] at hfull
    rw [show (a + a) / 2 + 1 = a + 1 by omega]
    calc
      (∑ r ∈ Finset.range (a + 1),
          ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff r)^2)
          = (2 * ∑ r ∈ Finset.range (a + 1),
              ((((1 : ℚ[X]) - X) * (1 + X)^(a + a)).coeff r)^2) / 2 := by
            ring
      _ = (((2 * Nat.choose (2 * (a + a)) (a + a) : ℚ) /
              (((a + a : ℕ) : ℚ) + 1))) / 2 := by
            rw [hfull]
      _ = (Nat.choose (2 * (a + a)) (a + a) : ℚ) /
            (((a + a : ℕ) : ℚ) + 1) := by
            ring
  · subst m
    have hfull := putnam_1965_a2_full_sq_closed (2 * a + 1)
    have hsym : ∀ r ≤ 2 * a + 2,
        ((((1 : ℚ[X]) - X) * (1 + X)^(2 * a + 1)).coeff ((2 * a + 2) - r)) =
          - ((((1 : ℚ[X]) - X) * (1 + X)^(2 * a + 1)).coeff r) := by
      intro r hr
      simpa [Nat.add_assoc] using putnam_1965_a2_coeff_antipal (2 * a + 1) r (by omega)
    have hs := putnam_1965_a2_half_full_even
      (fun r => ((((1 : ℚ[X]) - X) * (1 + X)^(2 * a + 1)).coeff r)) a hsym
    rw [hs] at hfull
    rw [show (2 * a + 1) / 2 + 1 = a + 1 by omega]
    calc
      (∑ r ∈ Finset.range (a + 1),
          ((((1 : ℚ[X]) - X) * (1 + X)^(2 * a + 1)).coeff r)^2)
          = (2 * ∑ r ∈ Finset.range (a + 1),
              ((((1 : ℚ[X]) - X) * (1 + X)^(2 * a + 1)).coeff r)^2) / 2 := by
            ring
      _ = (((2 * Nat.choose (2 * (2 * a + 1)) (2 * a + 1) : ℚ) /
              (((2 * a + 1 : ℕ) : ℚ) + 1))) / 2 := by
            rw [hfull]
      _ = (Nat.choose (2 * (2 * a + 1)) (2 * a + 1) : ℚ) /
            (((2 * a + 1 : ℕ) : ℚ) + 1) := by
            ring_nf

/--
Prove that $$\sum_{r=0}^{\lfloor\frac{n-1}{2}\rfloor} \left(\frac{n - 2r}{n} {n \choose r}\right)^2 = \frac{1}{n} {{2n - 2} \choose {n - 1}}$$ for every positive integer $n$.
-/
theorem putnam_1965_a2
: ∀ n > 0, ∑ r ∈ Finset.Icc 0 ((n - 1)/2), ((n - 2*r) * Nat.choose n r / (n : ℚ))^2 = (Nat.choose (2*n - 2) (n - 1))/(n : ℚ) :=
by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
      have hIcc : Finset.Icc 0 (((m + 1) - 1) / 2) = Finset.range (m / 2 + 1) := by
        ext r
        simp
      rw [hIcc]
      trans ∑ r ∈ Finset.range (m / 2 + 1),
        ((((1 : ℚ[X]) - X) * (1 + X)^m).coeff r)^2
      · refine Finset.sum_congr rfl ?_
        intro r hr
        have hrle : r ≤ m / 2 := by simpa [Nat.lt_succ_iff] using hr
        rw [← putnam_1965_a2_term_coeff_aux_rat m r hrle]
        norm_num [Nat.cast_add, Nat.cast_one]
      · rw [putnam_1965_a2_half_sq_closed,
          show 2 * (m + 1) - 2 = 2 * m by omega,
          show (m + 1) - 1 = m by omega]
        norm_num [Nat.cast_add, Nat.cast_one]
