import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ParametricCurveFibers
import Submission.Lib.K4CubicTests.PolynomialTaylor

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial

noncomputable section

theorem contDiffAt_curveHeight (H : MvPolynomial (Fin 3) ℝ)
    (ψ : ℝ → ThreeSpace) (x : ℝ) (hψ : ContDiffAt ℝ 1 ψ x) :
    ContDiffAt ℝ 1 (curveHeight H ψ) x :=
  (Submission.Obl.k4_prescribed_polynomial_visibility.contDiff_polynomial_eval
    H 1).contDiffAt.comp x hψ

theorem hasDerivAt_curveHeight (H : MvPolynomial (Fin 3) ℝ)
    (ψ : ℝ → ThreeSpace) (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (curveHeight H ψ)
      (∑ i, eval (fun j => ψ x j) (pderiv i H) * deriv (fun c => ψ c i) x) x := by
  have hc (i : Fin 3) : HasDerivAt (fun c => ψ c i) (deriv (fun c => ψ c i) x) x := by
    apply DifferentiableAt.hasDerivAt
    exact (EuclideanSpace.proj i : ThreeSpace →L[ℝ] ℝ).differentiableAt.comp x hψ
  exact Submission.Lib.K4CubicTests.hasDerivAt_eval_finite_polynomial_curve
    H (fun c i => ψ c i) (fun i => deriv (fun c => ψ c i) x) x hc

theorem curveHeight_X (ψ : ℝ → ThreeSpace) (i : Fin 3) :
    curveHeight (X i) ψ = fun c => ψ c i := by
  funext c
  simp [curveHeight]

/-- Algebraic cancellation in a reverse height selector. Its hidden
velocity is unrestricted; the two small relative visible gradients and the
bounded ratio of hidden gradients control the inverse height derivative. -/
theorem inverse_height_chain_bound (q r u : Fin 3 → ℝ) (r' H A : ℝ)
    (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hq : ∑ i, q i * u i = 1) (hr : ∑ i, r i * u i = r')
    (hrw : r 2 ≠ 0) (hratio : |q 2| ≤ A * |r 2|)
    (hx : |r 2 * q 0 - q 2 * r 0| ≤ H * |r 2|)
    (hy : |r 2 * q 1 - q 2 * r 1| ≤ H * |r 2|) :
    1 ≤ H * (|u 0| + |u 1|) + A * |r'| := by
  have hid : r 2 = (r 2 * q 0 - q 2 * r 0) * u 0 +
      (r 2 * q 1 - q 2 * r 1) * u 1 + q 2 * r' := by
    rw [Fin.sum_univ_three] at hq hr
    calc
      r 2 = r 2 * (q 0 * u 0 + q 1 * u 1 + q 2 * u 2) := by rw [hq, mul_one]
      _ = (r 2 * q 0 - q 2 * r 0) * u 0 +
          (r 2 * q 1 - q 2 * r 1) * u 1 +
          q 2 * (r 0 * u 0 + r 1 * u 1 + r 2 * u 2) := by ring
      _ = _ := by rw [hr]
  have hmul : |r 2| ≤ |r 2| * (H * (|u 0| + |u 1|) + A * |r'|) := by
    calc
      |r 2| = |(r 2 * q 0 - q 2 * r 0) * u 0 +
          (r 2 * q 1 - q 2 * r 1) * u 1 + q 2 * r'| := congrArg abs hid
      _ ≤ (|r 2 * q 0 - q 2 * r 0| * |u 0| +
          |r 2 * q 1 - q 2 * r 1| * |u 1|) + |q 2| * |r'| := by
        simpa only [abs_mul] using
          (abs_add_le ((r 2 * q 0 - q 2 * r 0) * u 0 +
            (r 2 * q 1 - q 2 * r 1) * u 1) (q 2 * r')).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (H * |r 2| * |u 0| + H * |r 2| * |u 1|) + A * |r 2| * |r'| :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hy (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hratio (abs_nonneg _))
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hrw)).mp
  simpa only [one_mul, mul_comm] using hmul

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
