import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.SignGraphFibers
import Submission.Lib.K4CubicTests.PolynomialTaylor

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

def graphPartial (H : MvPolynomial (Fin 3) ℝ) (i : Fin 3) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  eval (fun j => graphPoint ψ x j) (pderiv i H)

/-- The relative two-by-two polynomial Jacobian, in the visible and hidden
coordinates. It is evaluated at the ACTUAL selected approximate-band point. -/
def relativePlaneJacobian (Q R : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  pderiv 1 Q * pderiv 0 R - pderiv 1 R * pderiv 0 Q

theorem contDiffAt_graphHeight (H : MvPolynomial (Fin 3) ℝ)
    (ψ : ℝ → ℝ) (x : ℝ) (hψ : ContDiffAt ℝ 1 ψ x) :
    ContDiffAt ℝ 1 (graphHeight H ψ) x := by
  have hp : ContDiffAt ℝ 1 (graphPoint ψ) x := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiffAt_id
    · exact hψ
    · exact contDiffAt_const
  exact (Submission.Obl.k4_prescribed_polynomial_visibility.contDiff_polynomial_eval
    H 1).contDiffAt.comp x hp

theorem hasDerivAt_graphHeight (H : MvPolynomial (Fin 3) ℝ)
    (ψ : ℝ → ℝ) (x p : ℝ) (hψ : HasDerivAt ψ p x) :
    HasDerivAt (graphHeight H ψ) (graphPartial H 0 ψ x + graphPartial H 1 ψ x * p) x := by
  have hc (i : Fin 3) : HasDerivAt (fun s => graphPoint ψ s i) (![1, p, 0] i) x := by
    fin_cases i
    · exact hasDerivAt_id x
    · exact hψ
    · exact hasDerivAt_const x 0
  have h := Submission.Lib.K4CubicTests.hasDerivAt_eval_finite_polynomial_curve
    H (fun s i => graphPoint ψ s i) ![1, p, 0] x hc
  change HasDerivAt (fun s => eval (fun i => graphPoint ψ s i) H)
    (graphPartial H 0 ψ x + graphPartial H 1 ψ x * p) x
  simpa [Fin.sum_univ_three, graphPartial] using h

/-- The derivative of the freely chosen hidden coordinate cancels. Thus no
gradient transfer to a nearest root or global Hessian envelope is required. -/
theorem relativePlaneJacobian_graph (Q R : MvPolynomial (Fin 3) ℝ)
    (ψ : ℝ → ℝ) (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    eval (fun i => graphPoint ψ x i) (relativePlaneJacobian Q R) =
      graphPartial Q 1 ψ x * deriv (graphHeight R ψ) x -
      graphPartial R 1 ψ x * deriv (graphHeight Q ψ) x := by
  rw [(hasDerivAt_graphHeight Q ψ x _ hψ.hasDerivAt).deriv,
    (hasDerivAt_graphHeight R ψ x _ hψ.hasDerivAt).deriv]
  simp only [relativePlaneJacobian, eval_sub, eval_mul, graphPartial]
  ring

theorem two_height_separation_of_relative_jacobian
    (Q R : MvPolynomial (Fin 3) ℝ) (ψ : ℝ → ℝ) (x : ℝ)
    (hψ : DifferentiableAt ℝ ψ x) (U V G : ℝ)
    (hQ : |graphPartial Q 1 ψ x| ≤ U) (hR : |graphPartial R 1 ψ x| ≤ V)
    (hJ : G ≤ |eval (fun i => graphPoint ψ x i) (relativePlaneJacobian Q R)|) :
    G ≤ U * |deriv (graphHeight R ψ) x| + V * |deriv (graphHeight Q ψ) x| := by
  calc
    G ≤ |eval (fun i => graphPoint ψ x i) (relativePlaneJacobian Q R)| := hJ
    _ = |graphPartial Q 1 ψ x * deriv (graphHeight R ψ) x -
        graphPartial R 1 ψ x * deriv (graphHeight Q ψ) x| := by
      rw [relativePlaneJacobian_graph Q R ψ x hψ]
    _ ≤ |graphPartial Q 1 ψ x| * |deriv (graphHeight R ψ) x| +
        |graphPartial R 1 ψ x| * |deriv (graphHeight Q ψ) x| := by
      simpa only [abs_mul] using abs_sub
        (graphPartial Q 1 ψ x * deriv (graphHeight R ψ) x)
        (graphPartial R 1 ψ x * deriv (graphHeight Q ψ) x)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right hQ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hR (abs_nonneg _))

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
