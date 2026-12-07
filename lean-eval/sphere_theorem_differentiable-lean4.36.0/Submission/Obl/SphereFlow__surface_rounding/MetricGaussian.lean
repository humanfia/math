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

/-- Tensor smoothness implies smoothness of pairings of smooth fields. -/
theorem smooth_metric_pairings
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))) :
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  intro X Y hX hY
  change ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => inner ℝ (X x) (Y x))
  exact ContMDiff.inner_bundle (E := TangentSpace I) hX hY

/-- The full Gaussian curvature identity with an explicit metric. Positivity is
not assumed, so this also applies to a metric obtained by conformal rescaling. -/
theorem exists_smooth_gaussianCurvature
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov) :
    ∃ K : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ K ∧
      ∀ X Y : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ∀ x, g.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x) =
          K x * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) -
            g.inner x (X x) (Y x) ^ 2) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  let : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := hc
  refine ⟨gaussianCurvature cov htor hmet hdim,
    contMDiff_gaussianCurvature cov htor hmet hdim, ?_⟩
  intro X Y hX hY x
  have h := gaussianCurvature_identity cov htor hmet hdim x
    (⟨X, hX⟩ : Fields I M) (⟨Y, hY⟩ : Fields I M)
  rw [curvatureForm_apply, curvature_eq cov htor,
    metricForm_apply, metricForm_apply, metricForm_apply] at h
  exact h

end Submission.Obl.SphereFlow__surface_rounding
