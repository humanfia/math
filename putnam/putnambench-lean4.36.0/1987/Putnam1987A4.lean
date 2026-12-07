import Mathlib

open MvPolynomial Real

private def putnam_1987_a4_pair (s t : ℂ) : Fin 2 → ℂ := ![s, t]

private def putnam_1987_a4_triple (a b c : ℂ) : Fin 3 → ℂ := ![a, b, c]

private noncomputable def putnam_1987_a4_d20 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) 2

private noncomputable def putnam_1987_a4_d11 : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1

private noncomputable def putnam_1987_a4_d02 : Fin 2 →₀ ℕ := Finsupp.single (1 : Fin 2) 2

private noncomputable def putnam_1987_a4_restrict (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  eval₂Hom C ![(0 : MvPolynomial (Fin 2) ℂ), X 0, X 1] P

private noncomputable def putnam_1987_a4_lift (R : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  eval₂Hom C ![X 1, X 2] R

private noncomputable def putnam_1987_a4_shift (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  eval₂Hom C ![X 0, X 0 + X 1, X 0 + X 2] P

private lemma putnam_1987_a4_d20_ne_d11 :
    putnam_1987_a4_d20 ≠ putnam_1987_a4_d11 := by
  intro h
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  simp [putnam_1987_a4_d20, putnam_1987_a4_d11] at h0

private lemma putnam_1987_a4_d20_ne_d02 :
    putnam_1987_a4_d20 ≠ putnam_1987_a4_d02 := by
  intro h
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  simp [putnam_1987_a4_d20, putnam_1987_a4_d02] at h0

private lemma putnam_1987_a4_d11_ne_d02 :
    putnam_1987_a4_d11 ≠ putnam_1987_a4_d02 := by
  intro h
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  simp [putnam_1987_a4_d11, putnam_1987_a4_d02] at h0

private lemma putnam_1987_a4_fin2_degree (d : Fin 2 →₀ ℕ) :
    d.degree = d 0 + d 1 := by
  have hsum :=
    Finsupp.sum_fintype d (fun (_ : Fin 2) (n : ℕ) => n) (by intro i; rfl)
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_two]

private lemma putnam_1987_a4_fin2_degree_two_cases (d : Fin 2 →₀ ℕ)
    (h : d.degree = 2) :
    d = putnam_1987_a4_d20 ∨
      d = putnam_1987_a4_d11 ∨
      d = putnam_1987_a4_d02 := by
  have hsum : d 0 + d 1 = 2 := by
    simpa [putnam_1987_a4_fin2_degree] using h
  have h0le : d 0 ≤ 2 := by omega
  interval_cases h0 : d 0
  · right
    right
    ext i
    fin_cases i
    · simp [putnam_1987_a4_d02, h0]
    · simp [putnam_1987_a4_d02]
      omega
  · right
    left
    ext i
    fin_cases i
    · simp [putnam_1987_a4_d11, h0]
    · simp [putnam_1987_a4_d11]
      omega
  · left
    ext i
    fin_cases i
    · simp [putnam_1987_a4_d20, h0]
    · simp [putnam_1987_a4_d20]
      omega

private lemma putnam_1987_a4_poly_monomial_one_pow (x : ℂ) : ∀ m : ℕ,
    (Polynomial.monomial 1 x : Polynomial ℂ) ^ m = Polynomial.monomial m (x ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, putnam_1987_a4_poly_monomial_one_pow x m,
        Polynomial.monomial_mul_monomial]
      simp [pow_succ]

private lemma putnam_1987_a4_coeff_scaled_prod_fin2 (x : Fin 2 → ℂ)
    (d : Fin 2 →₀ ℕ) (n : ℕ) :
    (((Polynomial.C (x 0) * Polynomial.X) ^ d 0 *
      (Polynomial.C (x 1) * Polynomial.X) ^ d 1).coeff n) =
    (if d.degree = n then x 0 ^ d 0 * x 1 ^ d 1 else 0) := by
  have hdeg : d.degree = d 0 + d 1 := putnam_1987_a4_fin2_degree d
  rw [show (Polynomial.C (x 0) * Polynomial.X : Polynomial ℂ) =
      Polynomial.monomial 1 (x 0) by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp]
  rw [show (Polynomial.C (x 1) * Polynomial.X : Polynomial ℂ) =
      Polynomial.monomial 1 (x 1) by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp]
  rw [putnam_1987_a4_poly_monomial_one_pow,
    putnam_1987_a4_poly_monomial_one_pow, Polynomial.monomial_mul_monomial]
  by_cases h : d.degree = n
  · rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_pos (by omega), if_pos h]
  · rw [Polynomial.coeff_monomial, Finsupp.single_apply, if_neg (by omega), if_neg h]

private lemma putnam_1987_a4_eval_monomial_fin2 (x : Fin 2 → ℂ)
    (d : Fin 2 →₀ ℕ) (a : ℂ) :
    eval x ((monomial d) a : MvPolynomial (Fin 2) ℂ) =
    a * (x 0 ^ d 0 * x 1 ^ d 1) := by
  rw [eval_monomial]
  simp [Fin.prod_univ_two]

private lemma putnam_1987_a4_homogeneousComponent_monomial_eval_fin2
    (x : Fin 2 → ℂ) (d : Fin 2 →₀ ℕ) (a : ℂ) (n : ℕ) :
    eval x ((homogeneousComponent n) ((monomial d) a : MvPolynomial (Fin 2) ℂ)) =
    (if d.degree = n then a * (x 0 ^ d 0 * x 1 ^ d 1) else 0) := by
  rw [homogeneousComponent_apply]
  by_cases ha : a = 0
  · subst a
    simp
  · simp [support_monomial, ha, putnam_1987_a4_eval_monomial_fin2]

private lemma putnam_1987_a4_coeff_scaled_monomial_eq_eval_homogeneousComponent
    (x : Fin 2 → ℂ) (d : Fin 2 →₀ ℕ) (a : ℂ) (n : ℕ) :
    (eval₂Hom Polynomial.C (fun i : Fin 2 => Polynomial.C (x i) * Polynomial.X)
      ((monomial d) a)).coeff n =
    eval x ((homogeneousComponent n) ((monomial d) a : MvPolynomial (Fin 2) ℂ)) := by
  rw [eval₂Hom_monomial]
  simp [Fin.prod_univ_two]
  rw [putnam_1987_a4_coeff_scaled_prod_fin2,
    putnam_1987_a4_homogeneousComponent_monomial_eval_fin2]
  split_ifs <;> ring

private lemma putnam_1987_a4_coeff_scaled_eq_eval_homogeneousComponent
    (R : MvPolynomial (Fin 2) ℂ) (x : Fin 2 → ℂ) (n : ℕ) :
    (eval₂Hom Polynomial.C (fun i : Fin 2 => Polynomial.C (x i) * Polynomial.X) R).coeff n =
    eval x ((homogeneousComponent n) R) := by
  induction R using MvPolynomial.induction_on' with
  | monomial d a =>
      exact putnam_1987_a4_coeff_scaled_monomial_eq_eval_homogeneousComponent x d a n
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, LinearMap.map_add, eval_add]
      rw [hp, hq]

private lemma putnam_1987_a4_eval_scaled_poly (R : MvPolynomial (Fin 2) ℂ)
    (x : Fin 2 → ℂ) (u : ℂ) :
    Polynomial.eval u
      ((eval₂Hom Polynomial.C (fun i : Fin 2 => Polynomial.C (x i) * Polynomial.X) R)) =
    eval (fun i => x i * u) R := by
  induction R using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [eval₂Hom_monomial, eval_monomial]
      simp [Fin.prod_univ_two, mul_pow]
  | add p q hp hq =>
      rw [map_add, Polynomial.eval_add, eval_add]
      rw [hp, hq]

private lemma putnam_1987_a4_homogeneous_component_two_of_real_scale
    (R : MvPolynomial (Fin 2) ℂ)
    (hscale : ∀ s t u : ℝ,
      eval (putnam_1987_a4_pair ((u * s : ℝ) : ℂ) ((u * t : ℝ) : ℂ)) R =
        (u : ℂ) ^ 2 * eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R) :
    R = (homogeneousComponent 2) R := by
  let realSet : Set ℂ := Set.range fun r : ℝ => (r : ℂ)
  apply funext_set (fun _ : Fin 2 => realSet)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  rw [Set.mem_pi] at hx
  rcases hx 0 trivial with ⟨s, hs⟩
  rcases hx 1 trivial with ⟨t, ht⟩
  have hxpair : x = putnam_1987_a4_pair (s : ℂ) (t : ℂ) := by
    ext i
    fin_cases i
    · simpa [putnam_1987_a4_pair] using hs.symm
    · simpa [putnam_1987_a4_pair] using ht.symm
  subst x
  let S : Polynomial ℂ :=
    eval₂Hom Polynomial.C
      (fun i : Fin 2 =>
        Polynomial.C ((putnam_1987_a4_pair (s : ℂ) (t : ℂ)) i) * Polynomial.X) R
  have hpoly :
      S = Polynomial.C (eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R) *
        Polynomial.X ^ 2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    intro z hz
    rcases hz with ⟨u, rfl⟩
    simp only [Set.mem_setOf_eq]
    dsimp [S]
    change Polynomial.eval (u : ℂ)
        ((eval₂Hom Polynomial.C
          (fun i : Fin 2 =>
            Polynomial.C ((putnam_1987_a4_pair (s : ℂ) (t : ℂ)) i) *
              Polynomial.X) R)) =
      Polynomial.eval (u : ℂ)
        (Polynomial.C (eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R) *
          Polynomial.X ^ 2)
    rw [putnam_1987_a4_eval_scaled_poly]
    have harg :
        (fun i : Fin 2 => putnam_1987_a4_pair (s : ℂ) (t : ℂ) i * (u : ℂ)) =
          putnam_1987_a4_pair ((u * s : ℝ) : ℂ) ((u * t : ℝ) : ℂ) := by
      ext i
      fin_cases i <;> simp [putnam_1987_a4_pair, mul_comm]
    rw [harg]
    rw [hscale s t u]
    simp [pow_two]
    ring
  have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff 2) hpoly
  dsimp [S] at hcoeff
  change ((eval₂Hom Polynomial.C
      (fun i : Fin 2 =>
        Polynomial.C ((putnam_1987_a4_pair (s : ℂ) (t : ℂ)) i) * Polynomial.X)
      R).coeff 2) =
    (Polynomial.C (eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R) *
      Polynomial.X ^ 2).coeff 2 at hcoeff
  rw [putnam_1987_a4_coeff_scaled_eq_eval_homogeneousComponent] at hcoeff
  simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff.symm

private lemma putnam_1987_a4_homogeneous_two_fin2_eq_monomials
    (R : MvPolynomial (Fin 2) ℂ) (hR : R.IsHomogeneous 2) :
    R = monomial putnam_1987_a4_d20 (R.coeff putnam_1987_a4_d20) +
        monomial putnam_1987_a4_d11 (R.coeff putnam_1987_a4_d11) +
        monomial putnam_1987_a4_d02 (R.coeff putnam_1987_a4_d02) := by
  ext d
  by_cases hdeg : d.degree = 2
  · rcases putnam_1987_a4_fin2_degree_two_cases d hdeg with rfl | rfl | rfl
    · simp [coeff_monomial, Ne.symm putnam_1987_a4_d20_ne_d11,
        Ne.symm putnam_1987_a4_d20_ne_d02]
    · simp [coeff_monomial, putnam_1987_a4_d20_ne_d11,
        Ne.symm putnam_1987_a4_d11_ne_d02]
    · simp [coeff_monomial, putnam_1987_a4_d20_ne_d02,
        putnam_1987_a4_d11_ne_d02]
  · have hzero : R.coeff d = 0 := hR.coeff_eq_zero hdeg
    rw [hzero]
    have hne20 : putnam_1987_a4_d20 ≠ d := by
      intro hd
      apply hdeg
      rw [← hd]
      simp [putnam_1987_a4_d20]
    have hne11 : putnam_1987_a4_d11 ≠ d := by
      intro hd
      apply hdeg
      rw [← hd]
      simp [putnam_1987_a4_d11, putnam_1987_a4_fin2_degree]
    have hne02 : putnam_1987_a4_d02 ≠ d := by
      intro hd
      apply hdeg
      rw [← hd]
      simp [putnam_1987_a4_d02]
    simp [coeff_monomial, hne20, hne11, hne02]

private lemma putnam_1987_a4_coeff_d20_eq_eval
    (R : MvPolynomial (Fin 2) ℂ) (hR : R.IsHomogeneous 2) :
    R.coeff putnam_1987_a4_d20 =
      eval (putnam_1987_a4_pair 1 0) R := by
  have hrepr := putnam_1987_a4_homogeneous_two_fin2_eq_monomials R hR
  have heval :=
    congrArg (fun P : MvPolynomial (Fin 2) ℂ =>
      eval (putnam_1987_a4_pair 1 0) P) hrepr
  simp [putnam_1987_a4_eval_monomial_fin2, putnam_1987_a4_pair,
    putnam_1987_a4_d20, putnam_1987_a4_d11, putnam_1987_a4_d02] at heval
  exact heval.symm

private lemma putnam_1987_a4_coeff_d02_eq_eval
    (R : MvPolynomial (Fin 2) ℂ) (hR : R.IsHomogeneous 2) :
    R.coeff putnam_1987_a4_d02 =
      eval (putnam_1987_a4_pair 0 1) R := by
  have hrepr := putnam_1987_a4_homogeneous_two_fin2_eq_monomials R hR
  have heval :=
    congrArg (fun P : MvPolynomial (Fin 2) ℂ =>
      eval (putnam_1987_a4_pair 0 1) P) hrepr
  simp [putnam_1987_a4_eval_monomial_fin2, putnam_1987_a4_pair,
    putnam_1987_a4_d20, putnam_1987_a4_d11, putnam_1987_a4_d02] at heval
  exact heval.symm

private lemma putnam_1987_a4_coeff_d11_eq_eval
    (R : MvPolynomial (Fin 2) ℂ) (hR : R.IsHomogeneous 2) :
    R.coeff putnam_1987_a4_d11 =
      eval (putnam_1987_a4_pair (-1) (-1)) R -
        eval (putnam_1987_a4_pair 1 0) R -
        eval (putnam_1987_a4_pair 0 1) R := by
  have hrepr := putnam_1987_a4_homogeneous_two_fin2_eq_monomials R hR
  have hm11 :=
    congrArg (fun P : MvPolynomial (Fin 2) ℂ =>
      eval (putnam_1987_a4_pair (-1) (-1)) P) hrepr
  have h10 :=
    congrArg (fun P : MvPolynomial (Fin 2) ℂ =>
      eval (putnam_1987_a4_pair 1 0) P) hrepr
  have h01 :=
    congrArg (fun P : MvPolynomial (Fin 2) ℂ =>
      eval (putnam_1987_a4_pair 0 1) P) hrepr
  simp [putnam_1987_a4_eval_monomial_fin2, putnam_1987_a4_pair,
    putnam_1987_a4_d20, putnam_1987_a4_d11, putnam_1987_a4_d02] at hm11 h10 h01
  change R.coeff putnam_1987_a4_d11 =
    (eval ![-1, -1]) R - (eval ![1, 0]) R - (eval ![0, 1]) R
  rw [hm11, h10, h01]
  simp [putnam_1987_a4_d11]
  ring

private lemma putnam_1987_a4_eval_restrict (P : MvPolynomial (Fin 3) ℂ) (s t : ℂ) :
    eval (putnam_1987_a4_pair s t) (putnam_1987_a4_restrict P) =
      eval (putnam_1987_a4_triple 0 s t) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [putnam_1987_a4_restrict, eval₂Hom_monomial, eval_monomial]
      simp [putnam_1987_a4_pair, putnam_1987_a4_triple, Fin.prod_univ_three]
  | add p q hp hq =>
      rw [putnam_1987_a4_restrict, map_add, eval_add, eval_add]
      have hp' :
          eval (putnam_1987_a4_pair s t)
            (eval₂Hom C ![(0 : MvPolynomial (Fin 2) ℂ), X 0, X 1] p) =
          eval (putnam_1987_a4_triple 0 s t) p := by
        simpa [putnam_1987_a4_restrict] using hp
      have hq' :
          eval (putnam_1987_a4_pair s t)
            (eval₂Hom C ![(0 : MvPolynomial (Fin 2) ℂ), X 0, X 1] q) =
          eval (putnam_1987_a4_triple 0 s t) q := by
        simpa [putnam_1987_a4_restrict] using hq
      rw [hp', hq']

private lemma putnam_1987_a4_eval_lift (R : MvPolynomial (Fin 2) ℂ)
    (x s t : ℂ) :
    eval (putnam_1987_a4_triple x s t) (putnam_1987_a4_lift R) =
      eval (putnam_1987_a4_pair s t) R := by
  induction R using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [putnam_1987_a4_lift, eval₂Hom_monomial, eval_monomial]
      simp [putnam_1987_a4_pair, putnam_1987_a4_triple, Fin.prod_univ_two]
  | add p q hp hq =>
      rw [putnam_1987_a4_lift, map_add, eval_add, eval_add]
      have hp' :
          eval (putnam_1987_a4_triple x s t) (eval₂Hom C ![X 1, X 2] p) =
            eval (putnam_1987_a4_pair s t) p := by
        simpa [putnam_1987_a4_lift] using hp
      have hq' :
          eval (putnam_1987_a4_triple x s t) (eval₂Hom C ![X 1, X 2] q) =
            eval (putnam_1987_a4_pair s t) q := by
        simpa [putnam_1987_a4_lift] using hq
      rw [hp', hq']

private lemma putnam_1987_a4_eval_shift (P : MvPolynomial (Fin 3) ℂ) (x s t : ℂ) :
    eval (putnam_1987_a4_triple x s t) (putnam_1987_a4_shift P) =
      eval (putnam_1987_a4_triple x (x + s) (x + t)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a =>
      rw [putnam_1987_a4_shift, eval₂Hom_monomial, eval_monomial]
      simp [putnam_1987_a4_triple, Fin.prod_univ_three]
  | add p q hp hq =>
      rw [putnam_1987_a4_shift, map_add, eval_add, eval_add]
      have hp' :
          eval (putnam_1987_a4_triple x s t)
            (eval₂Hom C ![X 0, X 0 + X 1, X 0 + X 2] p) =
          eval (putnam_1987_a4_triple x (x + s) (x + t)) p := by
        simpa [putnam_1987_a4_shift] using hp
      have hq' :
          eval (putnam_1987_a4_triple x s t)
            (eval₂Hom C ![X 0, X 0 + X 1, X 0 + X 2] q) =
          eval (putnam_1987_a4_triple x (x + s) (x + t)) q := by
        simpa [putnam_1987_a4_shift] using hq
      rw [hp', hq']

private lemma putnam_1987_a4_norm_from_quad (b c : ℂ) (hb : ‖b‖ = (10 : ℝ))
    (hquad : (5 : ℂ) * b ^ 2 - 7 * b * c + 6 * c ^ 2 = 0) :
    ‖c‖ = ((5 : ℝ) / 3) * Real.sqrt 30 := by
  have hbne : b ≠ 0 := by
    intro hb0
    have : ‖b‖ = (0 : ℝ) := by simp [hb0]
    linarith
  let r : ℂ := c / b
  have hc_eq : c = b * r := by
    dsimp [r]
    field_simp [hbne]
  have hreq : (6 : ℂ) * r ^ 2 - 7 * r + 5 = 0 := by
    rw [hc_eq] at hquad
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hbne
    have hfactor :
        (5 : ℂ) * b ^ 2 - 7 * b * (b * r) + 6 * (b * r) ^ 2 =
          b ^ 2 * ((6 : ℂ) * r ^ 2 - 7 * r + 5) := by ring
    rw [hfactor] at hquad
    exact (mul_eq_zero.mp hquad).resolve_left hb2
  have him0 : ((12 : ℝ) * r.re - 7) * r.im = 0 := by
    have him := congrArg Complex.im hreq
    simp [pow_two] at him
    nlinarith
  have hre0 : (6 : ℝ) * r.re ^ 2 - 6 * r.im ^ 2 - 7 * r.re + 5 = 0 := by
    have hre := congrArg Complex.re hreq
    simp [pow_two] at hre
    nlinarith
  have hre_eq : r.re = (7 : ℝ) / 12 := by
    rcases mul_eq_zero.mp him0 with hx | hy
    · nlinarith
    · have hsq : ((12 : ℝ) * r.re - 7) ^ 2 = (-71 : ℝ) := by
        nlinarith
      nlinarith [sq_nonneg ((12 : ℝ) * r.re - 7)]
  have him_sq : r.im ^ 2 = (71 : ℝ) / 144 := by
    nlinarith
  have hnormsq : ‖r‖ ^ 2 = (5 : ℝ) / 6 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hnormr : ‖r‖ = Real.sqrt ((5 : ℝ) / 6) := by
    calc
      ‖r‖ = Real.sqrt (‖r‖ ^ 2) := (Real.sqrt_sq (norm_nonneg r)).symm
      _ = Real.sqrt ((5 : ℝ) / 6) := by rw [hnormsq]
  have hcnorm : ‖c‖ = (10 : ℝ) * ‖r‖ := by
    rw [hc_eq, norm_mul, hb]
  rw [hcnorm, hnormr]
  have hsquares :
      ((10 : ℝ) * Real.sqrt ((5 : ℝ) / 6)) ^ 2 =
        (((5 : ℝ) / 3) * Real.sqrt 30) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt, Real.sq_sqrt] <;> norm_num
  have hleft_nonneg : 0 ≤ (10 : ℝ) * Real.sqrt ((5 : ℝ) / 6) := by positivity
  have hright_nonneg : 0 ≤ ((5 : ℝ) / 3) * Real.sqrt 30 := by positivity
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsquares) with h | h
  · exact h
  · nlinarith

noncomputable abbrev putnam_1987_a4_solution : ℂ :=
  (((5 : ℝ) / 3) * Real.sqrt 30 : ℂ)
-- (5 / 3) * sqrt 30
/--
Let $P$ be a polynomial, with real coefficients, in three variables and $F$ be a function of two variables such that
\[
P(ux, uy, uz) = u^2 F(y-x,z-x) \quad \mbox{for all real $x,y,z,u$},
\]
and such that $P(1,0,0)=4$, $P(0,1,0)=5$, and $P(0,0,1)=6$. Also let $A,B,C$ be complex numbers with $P(A,B,C)=0$ and $|B-A|=10$. Find $|C-A|$.
-/
theorem putnam_1987_a4
(P : MvPolynomial (Fin 3) ℂ)
(hPreal : ∀ i : Fin 3 →₀ ℕ, (P.coeff i).im = 0)
(F : ℝ → ℝ → ℝ)
(vars : ℂ → ℂ → ℂ → (Fin 3 → ℂ))
(hvars : vars = fun a b c ↦ fun i ↦ ite (i = 0) a (ite (i = 1) b c))
(h : ∀ x y z u : ℝ, eval (vars (u * x) (u * y) (u * z)) P = u ^ 2 * F (y - x) (z - x))
(hPval : eval (vars 1 0 0) P = 4 ∧ eval (vars 0 1 0) P = 5 ∧ eval (vars 0 0 1) P = 6)
(A B C : ℂ)
(hPABC : eval (vars A B C) P = 0)
(habs : ‖B - A‖ = 10)
: (‖C - A‖ = putnam_1987_a4_solution) :=
by
  have _ := hPreal
  let R : MvPolynomial (Fin 2) ℂ := putnam_1987_a4_restrict P
  have hvars_triple : ∀ a b c : ℂ, vars a b c = putnam_1987_a4_triple a b c := by
    intro a b c
    ext i
    fin_cases i <;> simp [hvars, putnam_1987_a4_triple]
  have hP100 : eval (putnam_1987_a4_triple 1 0 0) P = (4 : ℂ) := by
    simpa [hvars_triple] using hPval.1
  have hP010 : eval (putnam_1987_a4_triple 0 1 0) P = (5 : ℂ) := by
    simpa [hvars_triple] using hPval.2.1
  have hP001 : eval (putnam_1987_a4_triple 0 0 1) P = (6 : ℂ) := by
    simpa [hvars_triple] using hPval.2.2
  have hscaleR : ∀ s t u : ℝ,
      eval (putnam_1987_a4_pair ((u * s : ℝ) : ℂ) ((u * t : ℝ) : ℂ)) R =
        (u : ℂ) ^ 2 * eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R := by
    intro s t u
    have hu :
        eval (putnam_1987_a4_triple 0 ((u * s : ℝ) : ℂ) ((u * t : ℝ) : ℂ)) P =
          (u : ℂ) ^ 2 * (F s t : ℂ) := by
      have htmp := h 0 s t u
      simpa [hvars_triple, putnam_1987_a4_triple, pow_two] using htmp
    have hbase :
        eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R = (F s t : ℂ) := by
      dsimp [R]
      rw [putnam_1987_a4_eval_restrict]
      have htmp := h 0 s t 1
      simpa [hvars_triple, putnam_1987_a4_triple] using htmp
    calc
      eval (putnam_1987_a4_pair ((u * s : ℝ) : ℂ) ((u * t : ℝ) : ℂ)) R
          = eval (putnam_1987_a4_triple 0 ((u * s : ℝ) : ℂ) ((u * t : ℝ) : ℂ)) P := by
              dsimp [R]
              rw [putnam_1987_a4_eval_restrict]
      _ = (u : ℂ) ^ 2 * (F s t : ℂ) := hu
      _ = (u : ℂ) ^ 2 * eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R := by
              rw [hbase]
  have hRhom_eq := putnam_1987_a4_homogeneous_component_two_of_real_scale R hscaleR
  have hRhom : R.IsHomogeneous 2 := by
    rw [hRhom_eq]
    exact homogeneousComponent_isHomogeneous 2 R
  have hR10 : eval (putnam_1987_a4_pair 1 0) R = (5 : ℂ) := by
    dsimp [R]
    rw [putnam_1987_a4_eval_restrict]
    simpa using hP010
  have hR01 : eval (putnam_1987_a4_pair 0 1) R = (6 : ℂ) := by
    dsimp [R]
    rw [putnam_1987_a4_eval_restrict]
    simpa using hP001
  have hRm11 : eval (putnam_1987_a4_pair (-1) (-1)) R = (4 : ℂ) := by
    dsimp [R]
    rw [putnam_1987_a4_eval_restrict]
    have hleft :
        eval (putnam_1987_a4_triple 0 (-1 : ℂ) (-1 : ℂ)) P =
          (F (-1) (-1) : ℂ) := by
      have htmp := h 0 (-1) (-1) 1
      simpa [hvars_triple, putnam_1987_a4_triple] using htmp
    have hright :
        eval (putnam_1987_a4_triple 1 0 0) P =
          (F (-1) (-1) : ℂ) := by
      have htmp := h 1 0 0 1
      simpa [hvars_triple, putnam_1987_a4_triple] using htmp
    calc
      eval (putnam_1987_a4_triple 0 (-1 : ℂ) (-1 : ℂ)) P = (F (-1) (-1) : ℂ) := hleft
      _ = eval (putnam_1987_a4_triple 1 0 0) P := hright.symm
      _ = 4 := hP100
  have hRpoly :
      R = monomial putnam_1987_a4_d20 (5 : ℂ) +
          monomial putnam_1987_a4_d11 (-7 : ℂ) +
          monomial putnam_1987_a4_d02 (6 : ℂ) := by
    have hrepr := putnam_1987_a4_homogeneous_two_fin2_eq_monomials R hRhom
    have hc20 : R.coeff putnam_1987_a4_d20 = (5 : ℂ) := by
      rw [putnam_1987_a4_coeff_d20_eq_eval R hRhom, hR10]
    have hc02 : R.coeff putnam_1987_a4_d02 = (6 : ℂ) := by
      rw [putnam_1987_a4_coeff_d02_eq_eval R hRhom, hR01]
    have hc11 : R.coeff putnam_1987_a4_d11 = (-7 : ℂ) := by
      rw [putnam_1987_a4_coeff_d11_eq_eval R hRhom, hRm11, hR10, hR01]
      norm_num
    rw [hrepr, hc20, hc11, hc02]
  have htrans : putnam_1987_a4_shift P = putnam_1987_a4_lift R := by
    let realSet : Set ℂ := Set.range fun r : ℝ => (r : ℂ)
    apply funext_set (fun _ : Fin 3 => realSet)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    rw [Set.mem_pi] at hx
    rcases hx 0 trivial with ⟨a, ha⟩
    rcases hx 1 trivial with ⟨s, hs⟩
    rcases hx 2 trivial with ⟨t, ht⟩
    have hxtriple : x = putnam_1987_a4_triple (a : ℂ) (s : ℂ) (t : ℂ) := by
      ext i
      fin_cases i
      · simpa [putnam_1987_a4_triple] using ha.symm
      · simpa [putnam_1987_a4_triple] using hs.symm
      · simpa [putnam_1987_a4_triple] using ht.symm
    subst x
    have hshiftF :
        eval (putnam_1987_a4_triple (a : ℂ) ((a + s : ℝ) : ℂ) ((a + t : ℝ) : ℂ)) P =
          (F s t : ℂ) := by
      have htmp := h a (a + s) (a + t) 1
      have hs_sub : (a + s) - a = s := by ring
      have ht_sub : (a + t) - a = t := by ring
      simpa [hvars_triple, putnam_1987_a4_triple, hs_sub, ht_sub] using htmp
    have hbaseF :
        eval (putnam_1987_a4_triple 0 (s : ℂ) (t : ℂ)) P = (F s t : ℂ) := by
      have htmp := h 0 s t 1
      simpa [hvars_triple, putnam_1987_a4_triple] using htmp
    calc
      eval (putnam_1987_a4_triple (a : ℂ) (s : ℂ) (t : ℂ)) (putnam_1987_a4_shift P)
          = eval (putnam_1987_a4_triple (a : ℂ) ((a : ℂ) + (s : ℂ)) ((a : ℂ) + (t : ℂ))) P := by
              rw [putnam_1987_a4_eval_shift]
      _ = eval (putnam_1987_a4_triple (a : ℂ) ((a + s : ℝ) : ℂ) ((a + t : ℝ) : ℂ)) P := by
              simp [putnam_1987_a4_triple]
      _ = (F s t : ℂ) := hshiftF
      _ = eval (putnam_1987_a4_triple 0 (s : ℂ) (t : ℂ)) P := hbaseF.symm
      _ = eval (putnam_1987_a4_pair (s : ℂ) (t : ℂ)) R := by
              dsimp [R]
              rw [putnam_1987_a4_eval_restrict]
      _ = eval (putnam_1987_a4_triple (a : ℂ) (s : ℂ) (t : ℂ)) (putnam_1987_a4_lift R) := by
              rw [putnam_1987_a4_eval_lift]
  have hPABC_triple : eval (putnam_1987_a4_triple A B C) P = 0 := by
    simpa [hvars_triple] using hPABC
  have htrans_eval :=
    congrArg (fun Q : MvPolynomial (Fin 3) ℂ =>
      eval (putnam_1987_a4_triple A (B - A) (C - A)) Q) htrans
  change eval (putnam_1987_a4_triple A (B - A) (C - A)) (putnam_1987_a4_shift P) =
    eval (putnam_1987_a4_triple A (B - A) (C - A)) (putnam_1987_a4_lift R) at htrans_eval
  rw [putnam_1987_a4_eval_shift, putnam_1987_a4_eval_lift] at htrans_eval
  have htriple_sub :
      putnam_1987_a4_triple A (A + (B - A)) (A + (C - A)) =
        putnam_1987_a4_triple A B C := by
    ext i
    fin_cases i <;> simp [putnam_1987_a4_triple]
  have hleftzero :
      eval (putnam_1987_a4_triple A (A + (B - A)) (A + (C - A))) P = 0 := by
    rw [htriple_sub]
    exact hPABC_triple
  have hRzero : eval (putnam_1987_a4_pair (B - A) (C - A)) R = 0 := by
    rw [hleftzero] at htrans_eval
    exact htrans_eval.symm
  have hquad : (5 : ℂ) * (B - A) ^ 2 - 7 * (B - A) * (C - A) +
      6 * (C - A) ^ 2 = 0 := by
    have heval :=
      congrArg (fun Q : MvPolynomial (Fin 2) ℂ =>
        eval (putnam_1987_a4_pair (B - A) (C - A)) Q) hRpoly
    change eval (putnam_1987_a4_pair (B - A) (C - A)) R =
      eval (putnam_1987_a4_pair (B - A) (C - A))
        (monomial putnam_1987_a4_d20 (5 : ℂ) +
          monomial putnam_1987_a4_d11 (-7 : ℂ) +
          monomial putnam_1987_a4_d02 (6 : ℂ)) at heval
    rw [hRzero] at heval
    symm at heval
    have hquad' :
        (5 : ℂ) * ((B - A) * (B - A)) + -(7 * ((B - A) * (C - A))) +
          6 * ((C - A) * (C - A)) = 0 := by
      simpa [putnam_1987_a4_eval_monomial_fin2, putnam_1987_a4_pair,
        putnam_1987_a4_d20, putnam_1987_a4_d11, putnam_1987_a4_d02, pow_two] using heval
    calc
      (5 : ℂ) * (B - A) ^ 2 - 7 * (B - A) * (C - A) + 6 * (C - A) ^ 2
          = (5 : ℂ) * ((B - A) * (B - A)) + -(7 * ((B - A) * (C - A))) +
              6 * ((C - A) * (C - A)) := by ring
      _ = 0 := hquad'
  have hnorm := putnam_1987_a4_norm_from_quad (B - A) (C - A) habs hquad
  simpa [putnam_1987_a4_solution] using congrArg (fun r : ℝ => (r : ℂ)) hnorm
