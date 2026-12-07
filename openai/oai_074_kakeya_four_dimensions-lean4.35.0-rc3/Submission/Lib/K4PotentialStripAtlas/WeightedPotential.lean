/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/WeightedPotential.lean.
   Actual witness/polynomial certificate export; earlier provenance retained. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.OriginalQuadraticRows
import Submission.Lib.K4PotentialPlaneMenus.AllOrderCoefficientRecovery

namespace Submission.Lib.K4PotentialStripAtlas.WeightedPotential
open Submission.Lib.K4PotentialPlaneMenus

open MvPolynomial Set
open Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

/-- Multiplying by the square of native time turns arbitrary constant
row fits into quadratic fits, including for linear or quadratic P. -/
def weighted (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 * P

def nonconstantPart (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  P - C (P.coeff 0)

theorem weighted_degree (P : MvPolynomial (Fin 3) ℝ) {q : ℕ}
    (hP : P.totalDegree ≤ q) : (weighted P).totalDegree ≤ q + 2 := by
  apply (totalDegree_mul _ _).trans
  have hh : (X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
    simpa using totalDegree_pow (X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) 2
  omega

/-- Every positive-order coefficient of P is literally a higher
coefficient of the time-weighted polynomial. No cancellation is possible. -/
theorem nonconstant_coefficient_le (P : MvPolynomial (Fin 3) ℝ)
    (m : Fin 3 →₀ ℕ) (hm : m ≠ 0) :
    |P.coeff m| ≤ coeffL1 (PlaneTailTransport.higherPart (weighted P)) := by
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 2 + m
  have hdegree : 3 ≤ d.degree := by
    have hmpos : 0 < m.degree := Nat.pos_of_ne_zero (fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h))
    dsimp only [d]
    simp only [map_add, Finsupp.degree_single]
    omega
  have he : (weighted P).coeff d = P.coeff m := by
    rw [weighted, X_pow_eq_monomial]
    exact (coeff_monomial_mul m (Finsupp.single 0 2) 1 P).trans (one_mul _)
  have hh := abs_coeff_le_coeffL1 (PlaneTailTransport.higherPart (weighted P)) d
  rwa [PlaneTailTransport.higherPart_coeff, ite_eq_left hdegree, he] at hh

/-- The small weighted-higher-part alternative controls the ENTIRE
nonconstant potential, including its affine and quadratic terms. -/
theorem nonconstant_mass_le (P : MvPolynomial (Fin 3) ℝ) {q : ℕ}
    (hP : P.totalDegree ≤ q) :
    coeffL1 (nonconstantPart P) ≤
      ((q : ℝ) + 1) ^ 3 * coeffL1 (PlaneTailTransport.higherPart (weighted P)) := by
  have hdeg : (nonconstantPart P).totalDegree ≤ q := (totalDegree_sub _ _).trans (max_le hP (by simp))
  have hcoeff (m : Fin 3 →₀ ℕ) :
      |(nonconstantPart P).coeff m| ≤ coeffL1 (PlaneTailTransport.higherPart (weighted P)) := by
    by_cases hm : m = 0
    · subst m
      simp only [nonconstantPart, coeff_sub, coeff_C, ite_true, sub_self, abs_zero]
      exact coeffL1_nonneg _
    · simpa only [nonconstantPart, coeff_sub, coeff_C, ite_eq_right (Ne.symm hm), sub_zero] using
        nonconstant_coefficient_le P m hm
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    coeffL1_le_of_coeff_le _ hdeg _ hcoeff

/-- A genuine original own fit and original value bound make each native
potential row close to its OWN constant. That constant can be arbitrarily large. -/
theorem original_constant_row
    (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (l : Line)
    {oldBound ownError intercept : ℝ}
    (hbound : ∀ t ∈ Icc F.t₀ (F.t₀ + F.q), |eval (point l t) R| ≤ oldBound)
    (hfit : ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
      |eval (point l t) R - eval (fun i : Fin 3 => point l t i.castSucc) P - intercept| ≤ ownError) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      |eval (TrajectoryPlaneTemplates.nativeBase F l τ)
        (NormalizedPotentialTests.normPotential F P) - (-intercept)| ≤ oldBound + ownError := by
  intro τ hτ
  have ht : F.t₀ + F.q * τ ∈ Icc F.t₀ (F.t₀ + F.q) := by
    constructor <;> nlinarith [hτ.1, hτ.2]
  have he := NormalizedPotentialTests.eval_normPotential F hq.ne' hD P l τ
  change |eval (fun i : Fin 3 => point (F.normTraj l) τ i.castSucc)
    (NormalizedPotentialTests.normPotential F P) - (-intercept)| ≤ _
  rw [he]
  have hh := abs_sub (eval (point l (F.t₀ + F.q * τ)) R)
    (eval (point l (F.t₀ + F.q * τ)) R -
      eval (fun i : Fin 3 => point l (F.t₀ + F.q * τ) i.castSucc) P - intercept)
  have hid : eval (point l (F.t₀ + F.q * τ)) R -
      (eval (point l (F.t₀ + F.q * τ)) R -
        eval (fun i : Fin 3 => point l (F.t₀ + F.q * τ) i.castSucc) P - intercept) =
      eval (fun i : Fin 3 => point l (F.t₀ + F.q * τ) i.castSucc) P - (-intercept) := by ring
  rw [hid] at hh
  exact hh.trans (add_le_add (hbound _ ht) (hfit _ ht))

/-- Constant fits on the true old interval give signed quadratic fits to
the weighted potential about EVERY counted row time, by polynomial Remez. -/
theorem weighted_signed_quadratic_fit (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame) (P : MvPolynomial (Fin 3) ℝ),
      P.totalDegree ≤ q → ∀ (l : Line) (c E : ℝ), 0 ≤ E →
      (∀ τ ∈ Icc (0 : ℝ) 1,
        |eval (TrajectoryPlaneTemplates.nativeBase F l τ) P - c| ≤ E) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ fit : Polynomial ℝ, fit.natDegree ≤ 2 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          |eval (fun i => TrajectoryPlaneTemplates.nativeBase F l τ i +
            t * TrajectoryPlaneTemplates.nativeDirection F l i)
              (weighted P) - fit.eval t| ≤ C * E := by
  refine ⟨(16 * (((q + 2 : ℕ) : ℝ) + 1)) ^ (q + 2), by positivity, ?_⟩
  intro F P hP l c E hE hfit τ hτ
  let row := lineRestrR (weighted P) (TrajectoryPlaneTemplates.nativeBase F l τ)
    (TrajectoryPlaneTemplates.nativeDirection F l)
  let fit : Polynomial ℝ := Polynomial.C c * (Polynomial.C τ + Polynomial.X) ^ 2
  have hfitdeg : fit.natDegree ≤ 2 := by
    apply Polynomial.natDegree_mul_le.trans
    have hh := Polynomial.natDegree_pow_le (p := (Polynomial.C τ + Polynomial.X : Polynomial ℝ)) (n := 2)
    have hlin : (Polynomial.C τ + Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    simp only [Polynomial.natDegree_C]
    omega
  let err := row - fit
  have herrdeg : err.natDegree ≤ q + 2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((natDegree_lineRestrR_le _ _ _).trans (weighted_degree P hP)) (by omega))
  have hsmall (s : ℝ) (hs : s ∈ Icc (-τ) (1 - τ)) : |err.eval s| ≤ E := by
    have hτs : τ + s ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hs.1, hs.2]
    have hrow : row.eval s = (τ + s) ^ 2 *
        eval (TrajectoryPlaneTemplates.nativeBase F l (τ + s)) P := by
      rw [eval_lineRestrR]
      have he := TrajectoryPlaneTemplates.nativeBase_row F l (τ + s) τ
      have he' : (fun i => TrajectoryPlaneTemplates.nativeBase F l τ i +
          s * TrajectoryPlaneTemplates.nativeDirection F l i) =
          TrajectoryPlaneTemplates.nativeBase F l (τ + s) := by
        simpa only [add_sub_cancel_left] using he.symm
      rw [he']
      simp only [weighted, map_mul, map_pow, eval_X]
      rfl
    have hfiteval : fit.eval s = c * (τ + s) ^ 2 := by simp [fit]
    have htime : (τ + s) ^ 2 ≤ 1 := by nlinarith [hτs.1, hτs.2]
    rw [Polynomial.eval_sub, hrow, hfiteval, show (τ + s) ^ 2 *
      eval (TrajectoryPlaneTemplates.nativeBase F l (τ + s)) P - c * (τ + s) ^ 2 =
      (τ + s) ^ 2 * (eval (TrajectoryPlaneTemplates.nativeBase F l (τ + s)) P - c) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul htime (hfit _ hτs) (abs_nonneg _) zero_le_one).trans_eq (one_mul E)
  have hb := Submission.Lib.K4ScalarActualSwitching.polynomial_remez_signed_interval err (q + 2) herrdeg
    (Icc (-τ) (1 - τ)) (η := 1) (E := E) (by norm_num) (by norm_num) hE
    (by intro t ht; constructor <;> linarith [hτ.1, hτ.2, ht.1, ht.2])
    (by rw [Real.volume_Icc]; simp) hsmall
  refine ⟨fit, hfitdeg, ?_⟩
  intro t ht
  simpa only [err, Polynomial.eval_sub, row, eval_lineRestrR, div_one] using hb t ht

/-- The literal ORIGINAL value and own-intercept bounds supply every
signed quadratic row fit used by the weighted plane decoder. -/
theorem weighted_original_row_fits (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame), 0 < F.q → IsUnit F.D.det →
      ∀ (R : Quad) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (l : Line) (oldBound ownError intercept : ℝ), 0 ≤ oldBound → 0 ≤ ownError →
      (∀ t ∈ Icc F.t₀ (F.t₀ + F.q), |eval (point l t) R| ≤ oldBound) →
      (∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
        |eval (point l t) R - eval (fun i : Fin 3 => point l t i.castSucc) P - intercept| ≤ ownError) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∃ fit : Polynomial ℝ, fit.natDegree ≤ 2 ∧
        ∀ t ∈ Icc (-1 : ℝ) 1,
          |eval (fun i => TrajectoryPlaneTemplates.nativeBase F l τ i +
            t * TrajectoryPlaneTemplates.nativeDirection F l i)
              (weighted (NormalizedPotentialTests.normPotential F P)) - fit.eval t| ≤
                C * (oldBound + ownError) := by
  obtain ⟨C, hC, hfit⟩ := weighted_signed_quadratic_fit q
  refine ⟨C, hC, ?_⟩
  intro F hq hD R P hP l oldBound ownError intercept hold hown hbound hownfit τ hτ
  apply hfit F (NormalizedPotentialTests.normPotential F P)
    ((NormalizedPotentialTests.normPotential_degree F P).trans hP)
    l (-intercept) (oldBound + ownError) (by positivity)
    (original_constant_row F hq hD R P l hbound hownfit) τ hτ

end

end Submission.Lib.K4PotentialStripAtlas.WeightedPotential
