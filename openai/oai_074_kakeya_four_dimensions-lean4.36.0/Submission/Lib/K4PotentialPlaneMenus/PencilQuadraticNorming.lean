/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/PencilQuadraticNorming.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.PlaneTailTransport

namespace Submission.Lib.K4PotentialPlaneMenus.PencilQuadraticNorming

open MvPolynomial Set
open scoped BigOperators

noncomputable section

private theorem exists_unit_coefficient_bound (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ q →
      ∀ E : ℝ, 0 ≤ E → (∀ t ∈ Icc (0 : ℝ) 1, |p.eval t| ≤ E) →
      ∀ n, |p.coeff n| ≤ C * E :=
  Submission.Lib.K4ScalarCoreTools.Simulation.Switching.exists_univariate_coefficient_constant q

/-- A radial row reads exactly the homogeneous coefficient of the plane
polynomial. Thus subtracting the plane's quadratic part also removes
exactly the quadratic part of EVERY row, with no coefficient-size loss. -/
theorem radial_row_coefficient {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (v : σ → ℝ) (n : ℕ) :
    (lineRestrR P 0 v).coeff n = eval v (homogeneousComponent n P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have hmon : lineRestrR (MvPolynomial.monomial m a) 0 v =
        Polynomial.C (a * ∏ i, v i ^ m i) * Polynomial.X ^ m.degree := by
      simp only [lineRestrR, eval₂_monomial]
      rw [Finsupp.prod_fintype _ _ (by intro i; simp)]
      simp only [linePolyR, Pi.zero_apply, Polynomial.C_0, zero_add, mul_pow, ← Polynomial.C_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      simp only [map_mul]
      ring
    rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a rfl)]
    split_ifs with h
    · rw [eval_monomial, Finsupp.prod_fintype _ _ (by intro i; simp)]
      simp only [mul_one]
    · simp only [map_zero, mul_zero]
  | add P Q hP hQ =>
    simpa only [lineRestrR, eval₂_add, Polynomial.coeff_add, map_add] using congrArg₂ (· + ·) hP hQ

theorem radial_row_higher_coefficient (P : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (n : ℕ) :
    (lineRestrR (PlaneTailTransport.higherPart P) 0 v).coeff n =
      if 3 ≤ n then (lineRestrR P 0 v).coeff n else 0 := by
  rw [radial_row_coefficient, radial_row_coefficient]
  have hh : homogeneousComponent n (PlaneTailTransport.higherPart P) =
      if 3 ≤ n then homogeneousComponent n P else 0 := by
    by_cases hn : 3 ≤ n
    · simp only [if_pos hn]
      ext m
      rw [coeff_homogeneousComponent, PlaneTailTransport.higherPart_coeff, coeff_homogeneousComponent]
      by_cases hm : m.degree = n
      · simp [hm, hn]
      · simp [hm]
    · simp only [if_neg hn]
      ext m
      rw [coeff_homogeneousComponent, PlaneTailTransport.higherPart_coeff]
      by_cases hm : m.degree = n
      · simp [hm, hn]
      · simp [hm]
  rw [hh]
  split_ifs <;> simp

/-- Whole quadratic fits on a separated pencil control all higher plane
coefficients. Each actual row may have its own arbitrary quadratic fit. -/
theorem plane_tail_of_quadratic_pencil (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ q →
      ∀ (v : Fin (q + 1) → ℝ) (fit : Fin (q + 1) → Polynomial ℝ) (K E : ℝ),
      1 ≤ K → 0 ≤ E → (∀ i, (fit i).natDegree ≤ 2) →
      (∀ i, |v i| ≤ K) → (∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|) →
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
        |eval ![t, t * v i] P - (fit i).eval t| ≤ E) →
      ∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree → |P.coeff m| ≤ C * K ^ (3 * q) * E := by
  obtain ⟨Cr, hCr, hrow⟩ := exists_unit_coefficient_bound q
  obtain ⟨Cp, hCp, hpencil⟩ := polynomial_plane_bound_of_pencil q
  obtain ⟨Cc, hCc, hcoeff⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 2 q
  refine ⟨Cc * Cp * ((q : ℝ) + 1) * Cr, by positivity, ?_⟩
  intro P hP v fit K E hK hE hfitdeg hv hsep hfit m hm
  let W := PlaneTailTransport.higherPart P
  have hW : W.totalDegree ≤ q := (totalDegree_sub _ _).trans
    (max_le hP ((PlaneTailTransport.lowQuadraticPart_degree P).trans hq))
  have hrowcoeff (i : Fin (q + 1)) (n : ℕ) :
      |(lineRestrR W 0 ![1, v i]).coeff n| ≤ Cr * E := by
    rw [radial_row_higher_coefficient]
    split_ifs with hn
    · let err := lineRestrR P 0 ![1, v i] - fit i
      have hdeg : err.natDegree ≤ q :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le ((natDegree_lineRestrR_le _ _ _).trans hP) ((hfitdeg i).trans hq))
      have hb := hrow err hdeg E hE (fun t ht => ?_) n
      · have hz : (fit i).coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hfitdeg i) (by omega))
        simpa only [err, Polynomial.coeff_sub, hz, sub_zero] using hb
      · rw [Polynomial.eval_sub, eval_lineRestrR]
        convert hfit i t ⟨by linarith [ht.1], ht.2⟩ using 2
        congr 1
        apply congrArg (fun z : Fin 2 → ℝ => eval z P)
        funext j
        fin_cases j <;> simp
    · simp only [abs_zero]
      positivity
  have hsmall (i : Fin (q + 1)) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |eval ![t, t * v i] W| ≤ ((q : ℝ) + 1) * Cr * E * K ^ q := by
    let p := lineRestrR W 0 ![1, v i]
    have hp : p.natDegree ≤ q := (natDegree_lineRestrR_le _ _ _).trans hW
    have heval : p.eval t = eval ![t, t * v i] W := by
      rw [eval_lineRestrR]
      apply congrArg (fun z : Fin 2 → ℝ => eval z W)
      funext j
      fin_cases j <;> simp
    rw [← heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    calc
      _ ≤ ∑ n ∈ Finset.range (q + 1), |p.coeff n * t ^ n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range (q + 1), Cr * E := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul, abs_pow]
        simpa only [mul_one] using mul_le_mul (hrowcoeff i n)
          (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht)) (by positivity) (by positivity)
      _ ≤ ((q : ℝ) + 1) * Cr * E * K ^ q := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        simpa only [mul_assoc] using le_mul_of_one_le_right
          (show 0 ≤ ((q : ℝ) + 1) * (Cr * E) by positivity) (one_le_pow₀ hK : 1 ≤ K ^ q)
  have hbox (x : Fin 2 → ℝ) (hx : x ∈ Icc (0 : Fin 2 → ℝ) 1) :
      |eval x W| ≤ Cp * K ^ (2 * q) * (((q : ℝ) + 1) * Cr * E * K ^ q) := by
    have heq : x = ![x 0, x 1] := by funext i; fin_cases i <;> simp
    rw [heq]
    exact hpencil W hW v K _ hK (by positivity) hv hsep hsmall (x 0) (x 1)
      (abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 0), hx.2 0⟩)
      (abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 1), hx.2 1⟩)
  have hb := hcoeff W hW _ (by positivity) hbox m
  have hmW : W.coeff m = P.coeff m := by rw [PlaneTailTransport.higherPart_coeff, if_pos hm]
  rw [hmW] at hb
  exact hb.trans_eq (by rw [show 3 * q = 2 * q + q by omega, pow_add]; ring)

end

end Submission.Lib.K4PotentialPlaneMenus.PencilQuadraticNorming
