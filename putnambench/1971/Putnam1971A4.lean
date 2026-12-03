import Mathlib

lemma putnam_1971_a4_exists_nat_four_div_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (4 : ℝ) / ((n : ℝ) + 2) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hNle : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 4 / ε < (n : ℝ) := lt_of_lt_of_le hN hNle
  have hlt2 : 4 / ε < (n : ℝ) + 2 := by linarith
  have hmul : (4 / ε) * ε < ((n : ℝ) + 2) * ε :=
    mul_lt_mul_of_pos_right hlt2 hε
  have hmul' : 4 < ε * ((n : ℝ) + 2) := by
    field_simp [hε.ne'] at hmul
    nlinarith
  have hden : 0 < (n : ℝ) + 2 := by positivity
  exact le_of_lt ((div_lt_iff₀ hden).2 hmul')

lemma putnam_1971_a4_ratio_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hS1 : 1 ≤ A + B) :
    2 * (A + B - 2) / (A + B) ≤ (A - 1) / B + (B - 1) / A := by
  have hS : 0 < A + B := add_pos hA hB
  rw [div_le_iff₀ hS]
  field_simp [hA.ne', hB.ne']
  nlinarith [sq_nonneg (A - B),
    mul_nonneg (sub_nonneg.mpr hS1) (sq_nonneg (A - B))]

lemma putnam_1971_a4_choose_adjacent_bound (n j : ℕ) :
    (2 * (n : ℝ) / ((n : ℝ) + 2)) * (n.choose j : ℝ) ≤
      (if 0 < j then (n.choose (j - 1) : ℝ) else 0) + (n.choose (j + 1) : ℝ) := by
  by_cases hj0 : j = 0
  · subst j
    simp [Nat.choose_zero_right, Nat.choose_one_right]
    have hden : 0 < (n : ℝ) + 2 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (n : ℝ)]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    by_cases hjn : j ≤ n
    · have hprevNat := Nat.choose_succ_right_eq n (j - 1)
      have hprev : (n.choose j : ℝ) * (j : ℝ) =
          (n.choose (j - 1) : ℝ) * ((n - (j - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by simpa [Nat.sub_add_cancel hjpos] using hprevNat)
      have hnextNat := Nat.choose_succ_right_eq n j
      have hnext : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
          (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
        exact_mod_cast hnextNat
      have hBcast : ((n - (j - 1) : ℕ) : ℝ) = (n : ℝ) - j + 1 := by
        have h1 : n - (j - 1) = n - j + 1 := by omega
        rw [h1]
        have hsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
          exact_mod_cast (Nat.sub_eq_iff_eq_add hjn).mpr (by omega)
        rw [Nat.cast_add, hsub]
        norm_num
      have hNsub : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
        exact_mod_cast (Nat.sub_eq_iff_eq_add hjn).mpr (by omega)
      have hBpos : 0 < (n : ℝ) - j + 1 := by
        have hjleR : (j : ℝ) ≤ n := by exact_mod_cast hjn
        nlinarith
      have hApos : 0 < (j : ℝ) + 1 := by positivity
      have hS1 : 1 ≤ ((j : ℝ) + 1) + ((n : ℝ) - j + 1) := by nlinarith
      have hratio := putnam_1971_a4_ratio_bound
        (A := (j : ℝ) + 1) (B := (n : ℝ) - j + 1) hApos hBpos hS1
      have hfactor : 2 * (n : ℝ) / ((n : ℝ) + 2) ≤
          (j : ℝ) / ((n : ℝ) - j + 1) + ((n : ℝ) - j) / ((j : ℝ) + 1) := by
        convert hratio using 1 <;> ring
      have hprev' : (n.choose (j - 1) : ℝ) =
          (n.choose j : ℝ) * (j : ℝ) / ((n : ℝ) - j + 1) := by
        rw [eq_div_iff hBpos.ne']
        rw [hprev, hBcast]
      have hnext' : (n.choose (j + 1) : ℝ) =
          (n.choose j : ℝ) * ((n : ℝ) - j) / ((j : ℝ) + 1) := by
        rw [eq_div_iff hApos.ne']
        rw [hnext, hNsub]
      have hc : 0 ≤ (n.choose j : ℝ) := by positivity
      calc
        (2 * (n : ℝ) / ((n : ℝ) + 2)) * (n.choose j : ℝ)
            ≤ ((j : ℝ) / ((n : ℝ) - j + 1) +
                ((n : ℝ) - j) / ((j : ℝ) + 1)) * (n.choose j : ℝ) :=
              mul_le_mul_of_nonneg_right hfactor hc
        _ = (if 0 < j then (n.choose (j - 1) : ℝ) else 0) +
              (n.choose (j + 1) : ℝ) := by
              simp [hjpos, hprev', hnext']
              ring
    · have hgt : n < j := Nat.lt_of_not_ge hjn
      have hc : (n.choose j : ℝ) = 0 := by simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hc, mul_zero]
      positivity

lemma putnam_1971_a4_coeff_formula (ε : ℝ) (n k : ℕ) :
    (((Polynomial.X + 1 : Polynomial ℝ)^n *
      (Polynomial.X^2 - Polynomial.C (2 - ε) * Polynomial.X + 1)).coeff k)
      = (if 2 ≤ k then ((n.choose (k - 2) : ℝ)) else 0) -
        (2 - ε) * (if 1 ≤ k then ((n.choose (k - 1) : ℝ)) else 0) +
        (n.choose k : ℝ) := by
  rw [mul_add, mul_sub]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [Polynomial.coeff_mul_X_pow']
  rw [show ((Polynomial.X + 1 : Polynomial ℝ) ^ n *
      (Polynomial.C (2 - ε) * Polynomial.X)) =
      (((Polynomial.X + 1 : Polynomial ℝ) ^ n * Polynomial.C (2 - ε)) *
        Polynomial.X ^ 1) by rw [pow_one, mul_assoc]]
  rw [Polynomial.coeff_mul_X_pow']
  rw [Polynomial.coeff_mul_C]
  simp only [mul_one]
  by_cases h2 : 2 ≤ k <;> by_cases h1 : 1 ≤ k <;>
    simp [h2, h1, Polynomial.coeff_X_add_one_pow] <;> ring

lemma putnam_1971_a4_univariate_coeff_nonneg (ε : ℝ) {n : ℕ}
    (hnε : (4 : ℝ) / ((n : ℝ) + 2) ≤ ε) (k : ℕ) :
    0 ≤ (((Polynomial.X + 1 : Polynomial ℝ)^n *
      (Polynomial.X^2 - Polynomial.C (2 - ε) * Polynomial.X + 1)).coeff k) := by
  rw [putnam_1971_a4_coeff_formula]
  by_cases hk0 : k = 0
  · subst k
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hden : 0 < (n : ℝ) + 2 := by positivity
    have hfactor : 2 - ε ≤ 2 * (n : ℝ) / ((n : ℝ) + 2) := by
      have hcalc : 2 - (4 : ℝ) / ((n : ℝ) + 2) =
          2 * (n : ℝ) / ((n : ℝ) + 2) := by
        field_simp [hden.ne']
        ring
      nlinarith
    have hc : 0 ≤ (n.choose j : ℝ) := by positivity
    have hmul : (2 - ε) * (n.choose j : ℝ) ≤
        (2 * (n : ℝ) / ((n : ℝ) + 2)) * (n.choose j : ℝ) :=
      mul_le_mul_of_nonneg_right hfactor hc
    have hadj := putnam_1971_a4_choose_adjacent_bound n j
    have hmain : (2 - ε) * (n.choose j : ℝ) ≤
        (if 0 < j then (n.choose (j - 1) : ℝ) else 0) +
          (n.choose (j + 1) : ℝ) := hmul.trans hadj
    by_cases hj0 : 0 < j
    · have hj1 : 1 ≤ j := hj0
      simp [hj0, hj1] at hmain ⊢
      nlinarith
    · have hjzero : j = 0 := Nat.eq_zero_of_not_pos hj0
      subst j
      simp at hmain ⊢
      nlinarith

lemma putnam_1971_a4_homog_pow (n : ℕ) :
    Polynomial.homogenize ((Polynomial.X + 1 : Polynomial ℝ)^n) n =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      rw [Polynomial.homogenize_mul]
      · rw [ih]
        simp
      · change ((Polynomial.X + Polynomial.C (1 : ℝ))^n).natDegree ≤ n
        rw [Polynomial.natDegree_pow_X_add_C]
      · change (Polynomial.X + Polynomial.C (1 : ℝ)).natDegree ≤ 1
        rw [Polynomial.natDegree_X_add_C]

lemma putnam_1971_a4_homog_quad (ε : ℝ) :
    Polynomial.homogenize
      (Polynomial.X^2 - Polynomial.C (2 - ε) * Polynomial.X + 1 : Polynomial ℝ) 2 =
      (MvPolynomial.X 0)^2 - (MvPolynomial.C (2 - ε))*(MvPolynomial.X 0)*
        (MvPolynomial.X 1) + (MvPolynomial.X 1)^2 := by
  rw [Polynomial.homogenize_add, Polynomial.homogenize_sub]
  rw [Polynomial.homogenize_X_pow (R := ℝ) (m := 2) (n := 2) le_rfl]
  rw [Polynomial.homogenize_one]
  rw [Polynomial.homogenize_C_mul]
  simp [sq]
  ring_nf

lemma putnam_1971_a4_homog_target (ε : ℝ) (n : ℕ) :
    Polynomial.homogenize (((Polynomial.X + 1 : Polynomial ℝ)^n) *
      (Polynomial.X^2 - Polynomial.C (2 - ε) * Polynomial.X + 1)) (n + 2) =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)^n *
        ((MvPolynomial.X 0)^2 - (MvPolynomial.C (2 - ε))*(MvPolynomial.X 0)*
          (MvPolynomial.X 1) + (MvPolynomial.X 1)^2) := by
  rw [Polynomial.homogenize_mul]
  · rw [putnam_1971_a4_homog_pow, putnam_1971_a4_homog_quad]
  · change ((Polynomial.X + Polynomial.C (1 : ℝ))^n).natDegree ≤ n
    rw [Polynomial.natDegree_pow_X_add_C]
  · compute_degree!

/--
Show that for $\epsilon \in (0,1)$, the expression $(x + y)^n (x^2 - 2-\epsilon)xy + y^2)$ is a polynomial with positive coefficients for $n$ sufficiently large, where $n$ is an integer.
-/
theorem putnam_1971_a4
(ε : ℝ)
(hε : 0 < ε ∧ ε < 1)
(P : ℕ → ℝ → MvPolynomial (Fin 2) ℝ)
(hP : P = fun (n : ℕ) (δ : ℝ) => (MvPolynomial.X 0 + MvPolynomial.X 1)^n * ((MvPolynomial.X 0)^2 - (MvPolynomial.C (2 - δ))*(MvPolynomial.X 0)*(MvPolynomial.X 1) + (MvPolynomial.X 1)^2))
: ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin 2 →₀ ℕ, MvPolynomial.coeff i (P n ε) ≥ 0 :=
by
  obtain ⟨N, hN⟩ := putnam_1971_a4_exists_nat_four_div_le ε hε.1
  refine ⟨N, ?_⟩
  intro n hn i
  subst P
  dsimp
  rw [← putnam_1971_a4_homog_target ε n]
  rw [Polynomial.coeff_homogenize]
  split_ifs with hi
  · exact putnam_1971_a4_univariate_coeff_nonneg ε (hN n hn) (i 0)
  · norm_num
