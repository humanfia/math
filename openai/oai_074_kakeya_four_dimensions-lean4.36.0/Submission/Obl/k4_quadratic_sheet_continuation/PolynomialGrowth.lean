import Mathlib
import Submission.Obl.k4_scalar_sign_choice.ScalarChoice

/-!
# Polynomial growth of finite sign descriptions

The continuation argument needs the elementary growth theorem for a real
semialgebraic function.  The form used here concerns arbitrary sets with
bounded vertical fibres.  Above the roots of their finitely many defining
polynomials, the sign vector is constant; boundedness excludes that ray.
-/

namespace Submission.Obl.k4_quadratic_sheet_continuation

open Set Filter Polynomial
open scoped Topology

/-- A fixed polynomial has a polynomial upper bound at positive infinity. -/
theorem polynomial_eventually_norm_le (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ‖p.eval x‖ ≤ C * x ^ p.natDegree := by
  have h := p.isBigO_atTop_of_degree_le (X ^ p.natDegree) (by
    simpa only [degree_X_pow] using (degree_le_natDegree (p := p)))
  obtain ⟨C, hC⟩ := h.bound
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  simp only [eval_pow, eval_X, norm_pow, Real.norm_eq_abs, abs_of_nonneg hx0] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C])
    (pow_nonneg hx0 _))

/-- A nonzero real polynomial is bounded away from zero near positive infinity. -/
theorem polynomial_eventually_norm_ge {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c ≤ ‖p.eval x‖ := by
  by_cases hdeg : p.natDegree = 0
  · have hp0 : p.coeff 0 ≠ 0 := by
      intro hz
      exact hp (by rw [p.eq_C_of_natDegree_eq_zero hdeg, hz, C_0])
    refine ⟨‖p.coeff 0‖, norm_pos_iff.mpr hp0, Filter.Eventually.of_forall ?_⟩
    intro x
    rw [p.eq_C_of_natDegree_eq_zero hdeg, eval_C]
    simp
  · refine ⟨1, zero_lt_one, ?_⟩
    have hpos : 0 < p.degree := by
      rw [degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    simpa only [Real.norm_eq_abs] using (p.abs_tendsto_atTop hpos).eventually_ge_atTop 1

/-- A real-coefficient version of Cauchy's root estimate with a supplied coefficient bound. -/
theorem norm_root_le_of_coeff_le {p : Polynomial ℝ} (hp : p ≠ 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hcoeff : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ B * ‖p.leadingCoeff‖)
    {y : ℝ} (hy : p.eval y = 0) : ‖y‖ ≤ B + 1 := by
  have hroot := Polynomial.IsRoot.norm_lt_cauchyBound hp hy
  have hlead : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hsup : (((Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) : NNReal) : ℝ) ≤
      B * ‖p.leadingCoeff‖ := by
    have h : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
        (⟨B * ‖p.leadingCoeff‖, mul_nonneg hB (norm_nonneg _)⟩ : NNReal) := by
      apply Finset.sup_le
      intro i hi
      exact_mod_cast hcoeff i (Finset.mem_range.mp hi)
    exact_mod_cast h
  have hcb : (p.cauchyBound : ℝ) ≤ B + 1 := by
    simp only [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_one]
    simpa only [coe_nnnorm, add_comm] using
      add_le_add_right ((div_le_iff₀ hlead).mpr hsup) 1
  exact (show ‖y‖ < (p.cauchyBound : ℝ) from hroot).le.trans hcb

/-- Finitely many fixed polynomials admit a common exponent and constant. -/
theorem finite_polynomials_eventually_norm_le {ι : Type*} [Fintype ι]
    (p : ι → Polynomial ℝ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x : ℝ in atTop, ∀ i, ‖(p i).eval x‖ ≤ C * x ^ N := by
  classical
  choose c hc hb using fun i => polynomial_eventually_norm_le (p i)
  let N := Finset.univ.sup (fun i => (p i).natDegree)
  let C := (∑ i, c i) + 1
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => (hc i).le)) zero_lt_one
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro i
  have hcC : c i ≤ C := by
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => (hc j).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  calc
    ‖(p i).eval x‖ ≤ c i * x ^ (p i).natDegree := hx i
    _ ≤ C * x ^ N := by
      gcongr
      exact Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)

/-- Roots of a fixed bivariate polynomial grow at most polynomially in the
first variable, away from a bounded exceptional set of first coordinates. -/
theorem bivariate_roots_eventually_norm_le (P : Polynomial (Polynomial ℝ)) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℝ, P.map (evalRingHom x) ≠ 0 →
        (P.map (evalRingHom x)).eval y = 0 → ‖y‖ ≤ C * x ^ N := by
  classical
  by_cases hP : P = 0
  · exact ⟨0, 1, zero_lt_one, Filter.Eventually.of_forall (by simp [hP])⟩
  obtain ⟨N, C, hC, hcoeff⟩ := finite_polynomials_eventually_norm_le
    (fun i : Fin (P.natDegree + 1) => P.coeff i)
  obtain ⟨c, hc, hlead⟩ := polynomial_eventually_norm_ge (leadingCoeff_ne_zero.mpr hP)
  refine ⟨N, C / c + 1, by positivity, ?_⟩
  filter_upwards [hcoeff, hlead, eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
  intro y hp hy
  have hlnz : (evalRingHom x) P.leadingCoeff ≠ 0 := by
    exact norm_pos_iff.mp (lt_of_lt_of_le hc hl)
  have hle : (P.map (evalRingHom x)).leadingCoeff = P.leadingCoeff.eval x :=
    leadingCoeff_map_of_leadingCoeff_ne_zero (evalRingHom x) hlnz
  have hbound : ∀ i < (P.map (evalRingHom x)).natDegree,
      ‖(P.map (evalRingHom x)).coeff i‖ ≤
        (C / c * x ^ N) * ‖(P.map (evalRingHom x)).leadingCoeff‖ := by
    intro i hi
    have hiP : i < P.natDegree + 1 :=
      Nat.lt_succ_of_lt (hi.trans_le (natDegree_map_le))
    rw [coeff_map, hle]
    calc
      ‖(evalRingHom x) (P.coeff i)‖ ≤ C * x ^ N := hx ⟨i, hiP⟩
      _ = (C / c * x ^ N) * c := by field_simp
      _ ≤ (C / c * x ^ N) * ‖P.leadingCoeff.eval x‖ := by
        gcongr
  have hroot := norm_root_le_of_coeff_le hp (by positivity : 0 ≤ C / c * x ^ N) hbound hy
  have hone : 1 ≤ x ^ N := one_le_pow₀ hx1
  calc
    ‖y‖ ≤ C / c * x ^ N + 1 := hroot
    _ ≤ (C / c + 1) * x ^ N := by nlinarith

/-- The standard bivariate equivalence respects evaluation. -/
theorem eval_bivariate_symm (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((Polynomial.Bivariate.equivMvPolynomial ℝ).symm p).evalEval x y =
      MvPolynomial.eval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    fin_cases i <;> simp_all [Polynomial.evalEval_C]

/-- The signs of finitely many bivariate polynomials are constant on each
vertical ray above a polynomially growing threshold. -/
theorem finite_signs_eventually_constant_above {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) ℝ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y z : ℝ, C * x ^ N < y → C * x ^ N < z →
        ∀ i, SignType.sign (MvPolynomial.eval ![x, y] (p i)) =
          SignType.sign (MvPolynomial.eval ![x, z] (p i)) := by
  classical
  let P := fun i => (Polynomial.Bivariate.equivMvPolynomial ℝ).symm (p i)
  choose n c hc hb using fun i => bivariate_roots_eventually_norm_le (P i)
  let N := Finset.univ.sup n
  let C := (∑ i, c i) + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => (hc i).le)) zero_lt_one
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hb, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  intro y z hy hz i
  have hci : c i ≤ C := by
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (fun j _ => (hc j).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  have hni : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  have hbound : c i * x ^ n i ≤ C * x ^ N := by gcongr
  rw [← eval_bivariate_symm, ← eval_bivariate_symm]
  rw [← Polynomial.map_evalRingHom_eval, ← Polynomial.map_evalRingHom_eval]
  change SignType.sign (((P i).map (evalRingHom x)).eval y) =
    SignType.sign (((P i).map (evalRingHom x)).eval z)
  by_cases hp : (P i).map (evalRingHom x) = 0
  · simp [hp]
  apply Submission.Obl.k4_scalar_sign_choice.sign_eq_of_nonzero_interval
    (((P i).map (evalRingHom x)).continuous)
  intro r hr hzero
  have hrB : C * x ^ N < r := lt_of_lt_of_le (lt_min hy hz) hr.1
  have hrroot := hx i r hp hzero
  have hrnorm : r ≤ ‖r‖ := le_abs_self r
  linarith

/-- Bounded vertical fibres of a finite polynomial sign description have an
eventual polynomial upper bound. No continuity of the fibres is required. -/
theorem signDefinable_bounded_fibres_eventually_le
    {S : (Fin 2 → ℝ) → Prop}
    (hS : Submission.Obl.k4_scalar_sign_choice.SignDefinable S)
    (hbdd : ∀ x : ℝ, 2 ≤ x → BddAbove {y : ℝ | S ![x, y]}) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ y : ℝ, S ![x, y] → y ≤ C * x ^ N := by
  classical
  obtain ⟨m, p, A, hp⟩ := hS
  obtain ⟨N, C, hC, hsign⟩ := finite_signs_eventually_constant_above p
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [hsign, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  intro y hy
  by_contra hlarge
  have hyB : C * x ^ N < y := lt_of_not_ge hlarge
  obtain ⟨M, hM⟩ := hbdd x hx2
  let z := max (C * x ^ N + 1) (M + 1)
  have hzB : C * x ^ N < z := by dsimp [z]; linarith [le_max_left (C * x ^ N + 1) (M + 1)]
  have hzM : M < z := by dsimp [z]; linarith [le_max_right (C * x ^ N + 1) (M + 1)]
  have heq : (fun i => SignType.sign (MvPolynomial.eval ![x, y] (p i))) =
      (fun i => SignType.sign (MvPolynomial.eval ![x, z] (p i))) := funext (hx y z hyB hzB)
  have hzS : S ![x, z] := (hp _).mpr (heq ▸ (hp _).mp hy)
  exact hzM.not_ge (hM hzS)

/-- Compact-interval boundedness upgrades eventual polynomial growth to a
single power bound on the whole half-line. -/
theorem signDefinable_bounded_fibres_le_rpow
    {S : (Fin 2 → ℝ) → Prop}
    (hS : Submission.Obl.k4_scalar_sign_choice.SignDefinable S)
    (hcompact : ∀ R : ℝ, 2 ≤ R → ∃ M : ℝ,
      ∀ x ∈ Icc (2 : ℝ) R, ∀ y : ℝ, S ![x, y] → y ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ y : ℝ, S ![x, y] → y ≤ x ^ C := by
  have hbdd (x : ℝ) (hx : 2 ≤ x) : BddAbove {y : ℝ | S ![x, y]} := by
    obtain ⟨M, hM⟩ := hcompact x hx
    exact ⟨M, fun y hy => hM x ⟨hx, le_rfl⟩ y hy⟩
  obtain ⟨N, C, hC, hev⟩ := signDefinable_bounded_fibres_eventually_le hS hbdd
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨M, hM⟩ := hcompact (max 2 R) (le_max_left _ _)
  let K := max 1 (max C M)
  have hK1 : 1 ≤ K := le_max_left _ _
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near hK1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨((N + (j + 1) : ℕ) : ℝ), by positivity, ?_⟩
  intro x hx y hy
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hCK : C ≤ K := (le_max_left C M).trans (le_max_right 1 (max C M))
  have hMK : M ≤ K := (le_max_right C M).trans (le_max_right 1 (max C M))
  have hK : K ≤ x ^ (j + 1) := hj'.le.trans (pow_le_pow_left₀ (by norm_num) hx _)
  have hyK : y ≤ K * x ^ N := by
    by_cases hxR : R ≤ x
    · exact (hR x hxR y hy).trans (mul_le_mul_of_nonneg_right hCK (pow_nonneg hx0 _))
    · have hxsmall : x ∈ Icc (2 : ℝ) (max 2 R) :=
        ⟨hx, (le_of_not_ge hxR).trans (le_max_right _ _)⟩
      calc
        y ≤ M := hM x hxsmall y hy
        _ ≤ K := hMK
        _ ≤ K * x ^ N := le_mul_of_one_le_right (hK1.trans' zero_le_one) (one_le_pow₀ hx1)
  rw [Real.rpow_natCast]
  calc
    y ≤ K * x ^ N := hyK
    _ ≤ x ^ (j + 1) * x ^ N := mul_le_mul_of_nonneg_right hK (pow_nonneg hx0 _)
    _ = x ^ (N + (j + 1)) := by rw [pow_add]; ring

end Submission.Obl.k4_quadratic_sheet_continuation
