import Submission.Obl.SphereFlow__surface_rounding.Gaussian

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The hypotheses in the surface-rounding obligation give a smooth positive
Gaussian curvature function and the full sectional numerator identity for the
original metric. Constructing a new metric with locally constant curvature is
the additional analytic step required by the obligation. -/
theorem exists_smooth_positive_gaussianCurvature
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov)
    (hpos : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
        g.inner x (X x) (Y x) = 0 →
        0 < g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x)) :
    ∃ κ : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ κ ∧
      (∀ x, 0 < κ x) ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x, g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
          κ x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) -
            g.inner x (X x) (Y x) ^ 2) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  have heq (X Y Z W : Fields I M) (x : M) :
      curvatureForm cov x X Y Z W =
        g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Z x) (W x) := by
    rw [curvatureForm_apply, curvature_eq cov htor]
    rfl
  have hq (X Y : Fields I M) (x : M) :
      metricForm x X Y = g.inner x (X x) (Y x) := rfl
  refine ⟨gaussianCurvature cov htor hmet hdim,
    contMDiff_gaussianCurvature cov htor hmet hdim, ?_, ?_⟩
  · intro x
    apply gaussianCurvature_pos cov htor hmet hdim ?_ x
    intro X Y y hX hY hXY
    have h := hpos X Y X.contMDiff Y.contMDiff y hX hY hXY
    rwa [heq]
  · intro X Y hX hY x
    have h := gaussianCurvature_identity cov htor hmet hdim x
      (⟨X, hX⟩ : Fields I M) (⟨Y, hY⟩ : Fields I M)
    rw [heq, hq, hq, hq] at h
    exact h

end Submission.Obl.SphereFlow__surface_rounding
