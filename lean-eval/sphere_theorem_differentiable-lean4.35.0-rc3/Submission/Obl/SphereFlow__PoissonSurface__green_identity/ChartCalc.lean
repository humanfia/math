import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge
import Submission.Obl.constant_curvature_sphere.ChartMetric
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart
import Submission.Obl.SphereFlow__PoissonSurface__green_identity.LinAlg

/-!
# Calculus in the chart `extChartAt I x₀`

* `gChart g₀ x₀ y`: the metric read in the chart, exactly as in the frozen statement;
  it agrees with o002's `metricInChart` on the chart target, so it is smooth there and
  compatible with the Christoffel symbols `gammaInChart cov x₀`;
* `hessian_in_chart`: `X(Xw) - dw(∇_X X)` in the chart;
* `laplacian_in_chart`: the frame Laplacian `L` of the statement in the chart.
-/

open Bundle Set Filter ContinuousLinearMap Module
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem chart_symm_mem_source (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
  rw [← extChartAt_source I]; exact (extChartAt I x₀).map_target hy

/-- The inverse trivialization of the tangent bundle is the derivative of the inverse chart. -/
theorem symmL_eq_mfderiv (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    (triv (I := I) x₀).symmL ℝ ((extChartAt I x₀).symm y) =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y := by
  rw [TangentBundle.symmL_trivializationAt (chart_symm_mem_source x₀ hy), I.range_eq_univ,
    mfderivWithin_univ, (extChartAt I x₀).right_inv hy]

/-- The trivialization of the tangent bundle is the derivative of the chart. -/
theorem clmAt_eq_mfderiv (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    (triv (I := I) x₀).continuousLinearMapAt ℝ x = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x :=
  TangentBundle.continuousLinearMapAt_trivializationAt (by rwa [← extChartAt_source I])

/-- The derivative of the chart inverts the derivative of the inverse chart. -/
theorem mfderiv_chart_symm_apply (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) (v : E) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v) = v := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) hy
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  exact congrArg (fun L : E →L[ℝ] E => L v) h

/-- The derivative of a function along `dφ⁻¹ v`, read in the chart. -/
theorem mvfderiv_chart_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {g : M → F} {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hg : DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) y) (v : E) :
    mvfderiv I g ((extChartAt I x₀).symm y) (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v) =
      fderiv ℝ (g ∘ (extChartAt I x₀).symm) y v := by
  have hp : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hy
  have hyy : extChartAt I x₀ ((extChartAt I x₀).symm y) = y := (extChartAt I x₀).right_inv hy
  rw [mvfderiv_eq_fderiv_chart x₀ hp (by rwa [hyy]), mfderiv_chart_symm_apply x₀ hy, hyy]

/-- The derivative of a function at a point of the chart, read in the chart. -/
theorem mvfderiv_chart_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {g : M → F} {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hg : DifferentiableAt ℝ (g ∘ (extChartAt I x₀).symm) y)
    (v : TangentSpace I ((extChartAt I x₀).symm y)) :
    mvfderiv I g ((extChartAt I x₀).symm y) v =
      fderiv ℝ (g ∘ (extChartAt I x₀).symm) y
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y) v) := by
  have hp : (extChartAt I x₀).symm y ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hy
  have hyy : extChartAt I x₀ ((extChartAt I x₀).symm y) = y := (extChartAt I x₀).right_inv hy
  have e1 : fderiv ℝ (g ∘ (extChartAt I x₀).symm) (extChartAt I x₀ ((extChartAt I x₀).symm y)) =
      fderiv ℝ (g ∘ (extChartAt I x₀).symm) y := by rw [hyy]
  rw [mvfderiv_eq_fderiv_chart x₀ hp (by rwa [hyy]), e1]

variable [FiniteDimensional ℝ E]

/-- The metric read in the chart, as in the frozen statement. -/
noncomputable def gChart (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  (innerSL ℝ).bilinearComp
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem gChart_apply (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (y v w : E) :
    gChart g₀ x₀ y v w = g₀.inner ((extChartAt I x₀).symm y)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v)
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w) := rfl

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
theorem gChart_symm (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (y : E)
    (v w : E) : gChart g₀ x₀ y v w = gChart g₀ x₀ y w v := by
  simp only [gChart_apply]; exact g₀.symm _ _ _

theorem gChart_pos (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (v : E) (hv : v ≠ 0) : 0 < gChart g₀ x₀ y v v := by
  rw [gChart_apply]
  apply g₀.pos
  intro h0
  apply hv
  have := mfderiv_chart_symm_apply (I := I) x₀ hy v
  rw [← this]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) ((extChartAt I x₀).symm y)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v) = 0
  rw [h0, map_zero]

variable [T2Space M]

theorem gChart_eq_metricInChart (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
    gChart g₀ x₀ y = metricInChart (I := I) x₀ y := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  ext v w
  rw [gChart_apply, metricInChart, metric_apply]
  simp only [lift, symmL_eq_mfderiv x₀ hy]
  rfl

theorem contDiffOn_gChart (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) (x₀ : M) :
    ContDiffOn ℝ ∞ (gChart g₀ x₀) (extChartAt I x₀).target := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  exact (contDiffOn_metricInChart (I := I) x₀).congr fun y hy => gChart_eq_metricInChart g₀ x₀ hy

theorem gChart_eventuallyEq (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
    gChart g₀ x₀ =ᶠ[𝓝 y] metricInChart (I := I) x₀ := by
  filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy] with z hz
  exact gChart_eq_metricInChart g₀ x₀ hz

variable [CompleteSpace E]

/-- Metric compatibility of the chart metric with the chart Christoffel symbols. -/
theorem gChart_compatible (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (Bundle.RiemannianBundle.mk g₀) cov)
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) (h k v : E) :
    fderiv ℝ (gChart g₀ x₀) y h k v =
      gChart g₀ x₀ y (gammaInChart cov x₀ y h k) v + gChart g₀ x₀ y k (gammaInChart cov x₀ y h v) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  letI : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  have hT := isOpen_extChartAt_target (I := I) x₀
  have hd : DifferentiableAt ℝ (metricInChart (I := I) x₀) y :=
    ((contDiffOn_metricInChart (I := I) x₀).contDiffAt (hT.mem_nhds hy)).differentiableAt
      (by simp)
  have hc := metricInChart_compatible cov hmet x₀ hy h k v
  rw [(gChart_eventuallyEq g₀ x₀ hy).fderiv_eq, gChart_eq_metricInChart g₀ x₀ hy]
  rw [← hc, fderiv_clm_apply (hd.clm_apply (differentiableAt_const k)) (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const k)]
  simp

/-- Torsion freeness: the chart Christoffel symbols are symmetric. -/
theorem gammaInChart_symm (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (htor : cov.torsion = 0)
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) (h k : E) :
    gammaInChart cov x₀ y h k = gammaInChart cov x₀ y k h := by
  have hx : (extChartAt I x₀).symm y ∈ domain (I := I) x₀ := by
    rw [domain_eq]; exact chart_symm_mem_source x₀ hy
  exact gamma_symmetric cov htor x₀ hx h k

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
