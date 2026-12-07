import Submission.Obl.SphereFlow__connection_regularity.Metric

/-!
# Smooth metric duals and gradients

The inverse-metric regularity theorem from the accepted connection-regularity
obligation turns a smooth differential into a smooth vector field. These
constructions do not require compactness, connectedness, or orientability.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__connection_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Raise the index of a covector field using the metric. -/
noncomputable def metricDual (α : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (x : M) : TangentSpace I x :=
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (α x)

/-- The defining pairing identity for the metric dual. -/
theorem metricDual_inner (α : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (x : M) (v : TangentSpace I x) :
    inner ℝ (metricDual α x) v = α x v :=
  InnerProductSpace.toDual_symm_apply

/-- Smoothness of a covector tested against locally smooth fields implies
smoothness of its metric dual. -/
theorem contMDiffAt_metricDual (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) {x : M}
    (hα : ∀ Z : (y : M) → TangentSpace I y,
      ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (Z y)) x →
      ContMDiffAt I (modelWithCornersSelf ℝ ℝ) ∞ (fun y => α y (Z y)) x) :
    ContMDiffAt I I.tangent ∞ (fun y => TotalSpace.mk' E y (metricDual α y)) x := by
  apply contMDiffAt_vectorField_of_inner
  intro Z hZ
  simpa only [metricDual_inner] using hα Z hZ

/-- The gradient is the metric dual of the manifold differential. -/
noncomputable def gradient (u : M → ℝ) : (x : M) → TangentSpace I x :=
  metricDual (mvfderiv I u)

theorem gradient_inner (u : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (gradient (I := I) u x) v = mvfderiv I u x v :=
  metricDual_inner _ x v

/-- The gradient of a smooth scalar function is a smooth tangent field. -/
theorem contMDiff_gradient {u : M → ℝ}
    (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (gradient (I := I) u x)) := by
  intro x
  apply contMDiffAt_metricDual
  intro Z hZ
  exact contMDiffAt_mvfderiv_apply (hu x) hZ

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A smooth metric and a smooth scalar function have a globally smooth
metric gradient, stated with the explicit metric used by surface rounding. -/
theorem exists_smooth_gradient
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ∃ A : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (A x)) ∧
      ∀ (x : M) (v : TangentSpace I x), g.inner x (A x) v = mvfderiv I u x v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  exact ⟨gradient (I := I) u, contMDiff_gradient hu, gradient_inner u⟩

end Submission.Obl.SphereFlow__surface_rounding
