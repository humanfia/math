/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/QuadraticRows.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/QuadraticRows.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ResidualReturn
import Submission.Lib.K4PolynomialNorming.PolynomialLineField
import Submission.Lib.K4CubicTests.PolynomialTaylor
import Submission.Obl.k4_scalar_grid_cartesian_field.QuadraticDerivative

/-! Actual first directional tests from the frozen quadratic own-intercept fits. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4PolynomialNorming
open Submission.Lib.K4CubicTests

noncomputable section

def trajectoryDirection (l : Trajectory) : Fin 4 → ℝ :=
  ![1,l.2 3,l.2 4,l.2 5]

theorem point_eq_affine (l : Trajectory) (t : ℝ) :
    point l t = point l 0 + t • trajectoryDirection l := by
  ext i
  fin_cases i <;> simp [point, trajectoryDirection,
    Submission.Obl.k4_quadratic_finite_greedy_cover.x]

def trajectoryPolynomial (R : Poly) (l : Trajectory) : Polynomial ℝ :=
  affineTrajectoryPolynomial (point l 0) (trajectoryDirection l) R

theorem trajectoryPolynomial_eval (R : Poly) (l : Trajectory) (t : ℝ) :
    (trajectoryPolynomial R l).eval t = eval (point l t) R := by
  rw [trajectoryPolynomial, affineTrajectoryPolynomial_eval, ← point_eq_affine]

theorem trajectoryPolynomial_natDegree (R : Poly) (l : Trajectory) :
    (trajectoryPolynomial R l).natDegree ≤ R.totalDegree :=
  affineTrajectoryPolynomial_natDegree_le _ _ _

theorem trajectoryPolynomial_derivative (R : Poly) (l : Trajectory) (t : ℝ) :
    (trajectoryPolynomial R l).derivative.eval t =
      eval (point l t) (polynomialDirectionalDerivative (trajectoryDirection l) R) := by
  have hpoly := (trajectoryPolynomial R l).hasDerivAt t
  have hline := hasDerivAt_eval_polynomial_line R (point l 0) (trajectoryDirection l) t
  have hpoint (s : ℝ) : (fun i => point l 0 i + s * trajectoryDirection l i) =
      point l s := by
    ext i
    fin_cases i <;> simp [point, trajectoryDirection,
      Submission.Obl.k4_quadratic_finite_greedy_cover.x]
  have hfun : (fun s => eval (fun i => point l 0 i + s * trajectoryDirection l i) R) =
      (fun s => eval (point l s) R) := by
    funext s
    rw [hpoint s]
  rw [hfun, hpoint t] at hline
  have heq : (fun s => (trajectoryPolynomial R l).eval s) =
      (fun s => eval (point l s) R) := funext (trajectoryPolynomial_eval R l)
  rw [heq] at hpoly
  exact hpoly.unique hline

/-- Whole-block quadratic fits give the genuine physical directional test;
the only clock factor is the inverse original duration. -/
theorem quadratic_row_first_test (R : Poly) (hR : R.totalDegree ≤ 2) (l : Trajectory)
    {t₀ h E : ℝ} (hh : 0 < h)
    (hfit : ∀ t ∈ Icc t₀ (t₀ + h), |eval (point l t) R| ≤ E) :
    ∀ t ∈ Icc t₀ (t₀ + h),
      |eval (point l t) (polynomialDirectionalDerivative (trajectoryDirection l) R)| ≤
        26 * E / h := by
  have hdegree := (trajectoryPolynomial_natDegree R l).trans hR
  have hbound : ∀ t ∈ Icc t₀ (t₀ + h), |(trajectoryPolynomial R l).eval t| ≤ E := by
    simpa only [trajectoryPolynomial_eval] using hfit
  simpa only [trajectoryPolynomial_derivative] using
    Submission.Obl.k4_scalar_grid_cartesian_field.quadratic_derivative_block
      (trajectoryPolynomial R l) hdegree hh hbound

theorem residualTest_directional_independent (R : Poly) (P : MvPolynomial (Fin 3) ℝ)
    (c : ℝ) (v : Fin 4 → ℝ) :
    polynomialDirectionalDerivative v (residualTest R P c) =
      polynomialDirectionalDerivative v (residualTest R P 0) := by
  simp [polynomialDirectionalDerivative, residualTest,
    Submission.Lib.K4ContactNormalization.baseCalibratedTest, map_add]

def AtlasData.ownIntercept {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (b : Fin a.n) (l : Trajectory) : ℝ :=
  eval (point l ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level))
    (p.test (a.original b)) -
  eval (point l ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level) ∘ Fin.castSucc)
    (a.potential b)

section Atlas

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include ha in
/-- This is the literal atlas fit for its own original intercept, expressed
as one quadratic polynomial on the whole original block. -/
theorem AtlasData.Valid.quadratic_own_fit (b : Fin a.n) (l : Trajectory)
    (hl : l ∈ a.assigned b) (t : ℝ)
    (ht : t ∈ Icc ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level)
      (((p.bin (a.original b) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level)) :
    |eval (point l t)
      (residualTest (p.test (a.original b)) (a.potential b) (a.ownIntercept b l))| ≤
      Nk ^ α * delta Nk (p.r a.level + e *
        (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := by
  have hf := (ha.2.2.2.2.2.2.2.2.1 b).2.2.2.2.2.2.2.2 l hl t ht
  simpa only [eval_residualTest, AtlasData.ownIntercept, Function.comp_def, sub_sub] using hf

include ha in
/-- The bare quadratic atlas supplies actual first tests, with no native
sheet replacement, direction-breadth assertion, or selected-group prior. -/
theorem AtlasData.Valid.quadratic_own_first_test (b : Fin a.n) (l : Trajectory)
    (hl : l ∈ a.assigned b) :
    ∀ t ∈ Icc ((p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level)
      (((p.bin (a.original b) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level),
      |eval (point l t) (polynomialDirectionalDerivative (trajectoryDirection l)
        (residualTest (p.test (a.original b)) (a.potential b) (a.ownIntercept b l)))| ≤
        26 * (Nk ^ α * delta Nk (p.r a.level + e *
          (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk))) *
          (2 : ℝ) ^ p.T a.level := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 b).2
  have hR : (p.test (a.original b)).totalDegree ≤ 2 := hc.1.2.2.2.2.1
  have hP : (a.potential b).totalDegree ≤ 2 := hc.2.2.2.2.2.1
  have hfit := ha.quadratic_own_fit b l hl
  have hend : (p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level +
      ((2 : ℝ) ^ p.T a.level)⁻¹ =
        ((p.bin (a.original b) : ℝ) + 1) / (2 : ℝ) ^ p.T a.level := by ring
  have hh : (0 : ℝ) < ((2 : ℝ) ^ p.T a.level)⁻¹ := by positivity
  have hrow := quadratic_row_first_test
    (residualTest (p.test (a.original b)) (a.potential b) (a.ownIntercept b l))
    (residualTest_degree hR hP _) l
    (t₀ := (p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level)
    (E := Nk ^ α * delta Nk (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk))) hh
    (by simpa only [hend] using hfit)
  simpa only [hend, div_inv_eq_mul] using hrow

end Atlas

section Native

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- The native test has the corresponding genuine first test in its OWN
original clock. -/
theorem original_native_first_test (b : Fin p.C) (l : Trajectory) (hl : l ∈ p.assigned b) :
    ∀ t ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b)),
      |eval (point l t) (polynomialDirectionalDerivative (trajectoryDirection l) (p.test b))| ≤
        26 * (p.κ * delta Nk (p.r (p.lev b))) * (2 : ℝ) ^ p.T (p.lev b) := by
  have hc := hp.chart b
  have hR : (p.test b).totalDegree ≤ 2 := hc.2.2.2.2.1
  have hfit : ∀ t ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b)),
      |eval (point l t) (p.test b)| ≤ p.κ * delta Nk (p.r (p.lev b)) := by
    intro t ht
    exact ((hc.2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht).2.1
  have hend : (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b) +
      ((2 : ℝ) ^ p.T (p.lev b))⁻¹ =
        ((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b) := by ring
  have hh : (0 : ℝ) < ((2 : ℝ) ^ p.T (p.lev b))⁻¹ := by positivity
  have hrow := quadratic_row_first_test (p.test b) hR l
    (t₀ := (p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
    (E := p.κ * delta Nk (p.r (p.lev b))) hh (by simpa only [hend] using hfit)
  simpa only [hend, div_inv_eq_mul] using hrow

end Native

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
