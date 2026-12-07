import Mathlib

open Polynomial

noncomputable section

noncomputable abbrev putnam_1977_a1_solution : ℝ := -7 / 8
-- -7 / 8

private def putnam_1977_a1_point (y : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ := ![x, y x]

private lemma putnam_1977_a1_point_mem (y : ℝ → ℝ) (S : Finset ℝ) {x : ℝ}
    (hx : x ∈ S) :
    putnam_1977_a1_point y x ∈
      ({P : Fin 2 → ℝ | P 0 ∈ S ∧ P 1 = y (P 0)} : Set (Fin 2 → ℝ)) := by
  simp [putnam_1977_a1_point, hx]

private lemma putnam_1977_a1_exists_line
    (y : ℝ → ℝ) (S : Finset ℝ) (hS : S.card = 4)
    (hcol : Collinear ℝ {P : Fin 2 → ℝ | P 0 ∈ S ∧ P 1 = y (P 0)}) :
    ∃ m b : ℝ, ∀ x ∈ S, y x = m * x + b := by
  classical
  let G : Set (Fin 2 → ℝ) := {P : Fin 2 → ℝ | P 0 ∈ S ∧ P 1 = y (P 0)}
  obtain ⟨p0, v, hv⟩ :=
    (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) (s := G)).1 hcol
  have hcard_gt : 1 < S.card := by
    rw [hS]
    norm_num
  obtain ⟨a, ha, b, hb, hab⟩ := (Finset.one_lt_card).mp hcard_gt
  have hv0_ne : v 0 ≠ 0 := by
    intro hv0
    obtain ⟨ra, hra⟩ := hv (putnam_1977_a1_point y a)
      (putnam_1977_a1_point_mem y S ha)
    obtain ⟨rb, hrb⟩ := hv (putnam_1977_a1_point y b)
      (putnam_1977_a1_point_mem y S hb)
    have ha0 : a = ra * v 0 + p0 0 := by
      have h0 := congrFun hra 0
      simpa [putnam_1977_a1_point, Pi.smul_apply, Pi.add_apply, vadd_eq_add] using h0
    have hb0 : b = rb * v 0 + p0 0 := by
      have h0 := congrFun hrb 0
      simpa [putnam_1977_a1_point, Pi.smul_apply, Pi.add_apply, vadd_eq_add] using h0
    rw [hv0] at ha0 hb0
    have : a = b := by nlinarith
    exact hab this
  refine ⟨v 1 / v 0, p0 1 - (v 1 / v 0) * p0 0, ?_⟩
  intro x hx
  obtain ⟨r, hr⟩ := hv (putnam_1977_a1_point y x)
    (putnam_1977_a1_point_mem y S hx)
  have hx0 : x = r * v 0 + p0 0 := by
    have h0 := congrFun hr 0
    simpa [putnam_1977_a1_point, Pi.smul_apply, Pi.add_apply, vadd_eq_add] using h0
  have hy1 : y x = r * v 1 + p0 1 := by
    have h1 := congrFun hr 1
    simpa [putnam_1977_a1_point, Pi.smul_apply, Pi.add_apply, vadd_eq_add] using h1
  rw [hy1, hx0]
  field_simp [hv0_ne]
  ring

private def putnam_1977_a1_poly (m b : ℝ) : Polynomial ℝ :=
  C 2 * X ^ 4 + C 7 * X ^ 3 + C (3 - m) * X - C (5 + b)

private lemma putnam_1977_a1_poly_eval_eq_zero (m b x : ℝ)
    (hline : 2 * x ^ 4 + 7 * x ^ 3 + 3 * x - 5 = m * x + b) :
    (putnam_1977_a1_poly m b).eval x = 0 := by
  simp [putnam_1977_a1_poly]
  nlinarith

private lemma putnam_1977_a1_poly_natDegree (m b : ℝ) :
    (putnam_1977_a1_poly m b).natDegree = 4 := by
  unfold putnam_1977_a1_poly
  compute_degree!

private lemma putnam_1977_a1_poly_degree (m b : ℝ) :
    (putnam_1977_a1_poly m b).degree = 4 := by
  unfold putnam_1977_a1_poly
  compute_degree!

private lemma putnam_1977_a1_poly_leadingCoeff (m b : ℝ) :
    (putnam_1977_a1_poly m b).leadingCoeff = 2 := by
  rw [Polynomial.leadingCoeff]
  rw [putnam_1977_a1_poly_natDegree]
  unfold putnam_1977_a1_poly
  simp

private lemma putnam_1977_a1_poly_coeff_three (m b : ℝ) :
    (putnam_1977_a1_poly m b).coeff 3 = 7 := by
  unfold putnam_1977_a1_poly
  simp

private lemma putnam_1977_a1_sum_roots
    (S : Finset ℝ) (hS : S.card = 4) (m b : ℝ)
    (hroot : ∀ x ∈ S, (putnam_1977_a1_poly m b).eval x = 0) :
    (∑ x ∈ S, x) = -7 / 2 := by
  classical
  let p := putnam_1977_a1_poly m b
  have hpdeg : p.degree = (4 : WithBot ℕ) := by
    dsimp [p]
    exact putnam_1977_a1_poly_degree m b
  have hpnat : p.natDegree = 4 := by
    dsimp [p]
    exact putnam_1977_a1_poly_natDegree m b
  have hplc : p.leadingCoeff = 2 := by
    dsimp [p]
    exact putnam_1977_a1_poly_leadingCoeff m b
  have hpcoeff3 : p.coeff 3 = 7 := by
    dsimp [p]
    exact putnam_1977_a1_poly_coeff_three m b
  have hroots : p.roots = S.val := by
    refine Polynomial.roots_eq_of_degree_eq_card (p := p) ?_ ?_
    · intro x hx
      exact hroot x hx
    · rw [hS, hpdeg]
      norm_num
  have hroots_card : p.roots.card = p.natDegree := by
    rw [hroots, hpnat]
    simp [hS]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) hroots_card
  have hfacS : C (2 : ℝ) * (S.val.map fun a => X - C a).prod = p := by
    rw [hroots, hplc] at hfac
    exact hfac
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff 3) hfacS
  change (C (2 : ℝ) * (S.val.map fun a : ℝ => X - C a).prod).coeff 3 =
    p.coeff 3 at hcoeff
  have hprodcoeff : ((S.val.map fun a : ℝ => X - C a).prod).coeff 3 = -S.val.sum := by
    have hnext := Polynomial.multiset_prod_X_sub_C_coeff_card_pred (R := ℝ) (t := S.val) ?_
    · simpa [hS] using hnext
    · simp [hS]
  have hsum_eq : (2 : ℝ) * (-S.val.sum) = 7 := by
    rw [Polynomial.coeff_C_mul, hprodcoeff, hpcoeff3] at hcoeff
    simpa using hcoeff
  have hsum_val : S.val.sum = -7 / 2 := by
    nlinarith
  simpa using hsum_val

/--
Show that if four distinct points of the curve $y = 2x^4 + 7x^3 + 3x - 5$ are collinear, then their average $x$-coordinate is some constant $k$. Find $k$.
-/
theorem putnam_1977_a1
(y : ℝ → ℝ)
(hy : y = fun x ↦ 2 * x ^ 4 + 7 * x ^ 3 + 3 * x - 5)
(S : Finset ℝ)
(hS : S.card = 4)
: (Collinear ℝ {P : Fin 2 → ℝ | P 0 ∈ S ∧ P 1 = y (P 0)} → (∑ x ∈ S, x) / 4 = putnam_1977_a1_solution) :=
by
  intro hcol
  obtain ⟨m, b, hline⟩ := putnam_1977_a1_exists_line y S hS hcol
  have hroot : ∀ x ∈ S, (putnam_1977_a1_poly m b).eval x = 0 := by
    intro x hx
    have hxline := hline x hx
    rw [hy] at hxline
    exact putnam_1977_a1_poly_eval_eq_zero m b x hxline
  have hsum := putnam_1977_a1_sum_roots S hS m b hroot
  rw [putnam_1977_a1_solution]
  nlinarith
