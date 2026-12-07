import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.SheetClassWindow
import Submission.Lib.K4CubicTests.PolynomialTaylor

/-!
# The actual sheet derivative is the relative polynomial Jacobian

The hidden derivative of a native sheet cancels exactly. This identity is applied at the
EXACT original native sheet and its actual maximal-gradient points, so no gradient is
transported from an approximate incidence to a different root.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MeasureTheory Set MvPolynomial Filter
open scoped Topology

noncomputable section

def baseDirectional (P : MvPolynomial (Fin 4) ℝ) (v : SheetBase) : MvPolynomial (Fin 4) ℝ :=
  ∑ i : Fin 3, pderiv i.castSucc P * C (v i)

def relativeBaseJacobian (Q R : MvPolynomial (Fin 4) ℝ) (v : SheetBase) :
    MvPolynomial (Fin 4) ℝ :=
  pderiv (3 : Fin 4) Q * baseDirectional R v - pderiv (3 : Fin 4) R * baseDirectional Q v

/-- Exact implicit cancellation along an arbitrary REAL base direction. Neither a curvature
bound nor a denominator division occurs in this identity. -/
theorem sheetSignal_relative_jacobian (Q R : MvPolynomial (Fin 4) ℝ)
    (ψ : SheetBase → ℝ) (x v : SheetBase) (hψ : DifferentiableAt ℝ ψ x)
    (hR : DifferentiableAt ℝ (sheetSignal R ψ) x)
    (hzero : ∀ᶠ y in 𝓝 x, sheetSignal Q ψ y = 0) :
    eval (Fin.snoc (fun i => x i) (ψ x)) (relativeBaseJacobian Q R v) =
      eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Q) *
        fderiv ℝ (sheetSignal R ψ) x v := by
  let γ (s : ℝ) : SheetBase := x + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  let w' := fderiv ℝ ψ x v
  have hψ0 : HasFDerivAt ψ (fderiv ℝ ψ x) (γ 0) := by
    simpa only [γ, zero_smul, add_zero] using hψ.hasFDerivAt
  have hw : HasDerivAt (fun s => ψ (γ s)) w' 0 := hψ0.comp_hasDerivAt 0 hγ
  let zcurve (s : ℝ) : Fin 4 → ℝ := Fin.snoc (fun i => γ s i) (ψ (γ s))
  let z' : Fin 4 → ℝ := Fin.snoc (fun i => v i) w'
  have hz' (i : Fin 4) : HasDerivAt (fun s => zcurve s i) (z' i) 0 := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [zcurve, z', Fin.snoc_last] using hw
    · simpa only [zcurve, z', Fin.snoc_castSucc, γ, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, one_mul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hpolyQ := Submission.Lib.K4CubicTests.hasDerivAt_eval_finite_polynomial_curve Q zcurve z' 0 hz'
  have hpolyR := Submission.Lib.K4CubicTests.hasDerivAt_eval_finite_polynomial_curve R zcurve z' 0 hz'
  have hγt : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [γ, zero_smul, add_zero] using hγ.continuousAt.tendsto
  have hzero' : (fun s => eval (zcurve s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := hγt.eventually hzero
  have hq := (hpolyQ.congr_of_eventuallyEq hzero'.symm).unique (hasDerivAt_const 0 (0 : ℝ))
  have hR0 : HasFDerivAt (sheetSignal R ψ) (fderiv ℝ (sheetSignal R ψ) x) (γ 0) := by
    simpa only [γ, zero_smul, add_zero] using hR.hasFDerivAt
  have hr := hpolyR.unique (hR0.comp_hasDerivAt 0 hγ)
  rw [Fin.sum_univ_castSucc] at hq hr
  simp only [z', Fin.snoc_castSucc, Fin.snoc_last, zcurve, γ, zero_smul, add_zero] at hq hr
  change (∑ i : Fin 3, eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv i.castSucc Q) * v i) +
    eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) Q) * w' = 0 at hq
  change (∑ i : Fin 3, eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv i.castSucc R) * v i) +
    eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) R) * w' =
      fderiv ℝ (sheetSignal R ψ) x v at hr
  simp only [relativeBaseJacobian, baseDirectional, map_sub, map_mul, map_sum, eval_C]
  linear_combination
    eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) Q) * hr -
      eval (Fin.snoc (fun j => x j) (ψ x)) (pderiv (3 : Fin 4) R) * hq

/-- A quadratic signal gives a base directional polynomial of degree at most one. -/
theorem baseDirectional_degree (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (v : SheetBase) : (baseDirectional P v).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by
    simpa only [totalDegree_C, add_zero] using
      Submission.Lib.K4QuadraticSheets.totalDegree_pderiv_le' P i.castSucc (d := 1) hP)

/-- The relative Jacobian used by the slab has fixed degree two. -/
theorem relativeBaseJacobian_degree (Q R : MvPolynomial (Fin 4) ℝ)
    (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2) (v : SheetBase) :
    (relativeBaseJacobian Q R v).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans
      ((add_le_add (Submission.Lib.K4QuadraticSheets.totalDegree_pderiv_le' Q 3 (d := 1) hQ)
        (baseDirectional_degree R hR v)).trans (by norm_num))
  · exact (totalDegree_mul _ _).trans
      ((add_le_add (Submission.Lib.K4QuadraticSheets.totalDegree_pderiv_le' R 3 (d := 1) hR)
        (baseDirectional_degree Q hQ v)).trans (by norm_num))

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
