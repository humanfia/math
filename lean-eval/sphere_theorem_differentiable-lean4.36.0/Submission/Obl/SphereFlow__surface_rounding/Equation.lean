import Submission.Obl.SphereFlow__surface_rounding.Trace
import Submission.Obl.SphereFlow__surface_rounding.Gaussian

/-!
# The scalar surface equation

The equation quantified over smooth orthonormal fields is equivalent to the
usual scalar Liouville equation for the smooth Gaussian curvature and the
Laplacian. This is an equivalence of formulations, not an existence theorem for
solutions of the nonlinear equation.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
  (hdim : Module.finrank ℝ E = 2)

/-- Every orthonormal pair computes the same Gaussian curvature. -/
theorem gaussianCurvature_eq_sectional (X Y : Fields I M) (x : M)
    (hX : inner ℝ (X x) (X x) = 1) (hY : inner ℝ (Y x) (Y x) = 1)
    (hXY : inner ℝ (X x) (Y x) = 0) :
    inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
      gaussianCurvature cov htor hmet hdim x := by
  have h := gaussianCurvature_identity cov htor hmet hdim x X Y
  rw [curvatureForm_apply, curvature_eq cov htor] at h
  simpa only [metricForm_apply, hX, hY, hXY, zero_pow (by decide : 2 ≠ 0),
    mul_one, one_mul, sub_zero] using h

/-- The scalar Liouville equation is equivalent to the orthonormal-field
formulation that uses only the challenge's differential and curvature symbols. -/
theorem liouville_equation_iff {u : M → ℝ}
    (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) (k : ℝ) :
    (∀ x, laplacian cov u x =
      gaussianCurvature cov htor hmet hdim x - k * Real.exp (2 * u x)) ↔
    (∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 →
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
        mvfderiv I u x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) -
        mvfderiv I u x (cov Y x (Y x))) =
      inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) -
        k * Real.exp (2 * u x)) := by
  constructor
  · intro h X Y hX hY x hx hy hxy
    have hΔ := laplacian_eq_second_derivatives hdim cov hmet hu X Y hX hY x hx hy hxy
    have hK : inner ℝ (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
        gaussianCurvature cov htor hmet hdim x :=
      gaussianCurvature_eq_sectional cov htor hmet hdim
        (⟨X, hX⟩ : Fields I M) (⟨Y, hY⟩ : Fields I M) x hx hy hxy
    rw [← hΔ, hK]
    exact h x
  · intro h x
    obtain ⟨X, Y, hx, hy, hxy⟩ := exists_orthonormal_fields (I := I) hdim x
    have hΔ := laplacian_eq_second_derivatives hdim cov hmet hu X Y
      X.contMDiff Y.contMDiff x hx hy hxy
    have hK := gaussianCurvature_eq_sectional cov htor hmet hdim X Y x hx hy hxy
    have hx' := h X Y X.contMDiff Y.contMDiff x hx hy hxy
    rw [← hΔ, hK] at hx'
    exact hx'

end Submission.Obl.SphereFlow__surface_rounding
