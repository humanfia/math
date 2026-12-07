import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Frame
import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Charts
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart
import Submission.Obl.constant_curvature_sphere.ChartConnection

/-! # The differential operator in a fixed chart -/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

/-- A vector field in the tangent trivialization associated to a fixed chart. -/
noncomputable def chartField (x₀ : M) (X : (x : M) → TangentSpace I x) (z : E) : E :=
  coord x₀ X ((extChartAt I x₀).symm z)

omit [I.Boundaryless] in
/-- On the chart source, the tangent trivialization is the derivative of the chart. -/
theorem chartField_eq (x₀ : M) (X : (x : M) → TangentSpace I x)
    {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    chartField x₀ X (extChartAt I x₀ x) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x (X x) := by
  have hx' : x ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
  rw [chartField, (extChartAt I x₀).left_inv hx]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] E => L (X x))
    (TangentBundle.continuousLinearMapAt_trivializationAt hx')

omit [I.Boundaryless] in
/-- Smooth vector fields have smooth representatives on the whole fixed chart. -/
theorem contDiffOn_chartField (x₀ : M) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) :
    ContDiffOn ℝ ∞ (chartField x₀ X) (extChartAt I x₀).target := by
  have hcoord : ContMDiffOn I 𝓘(ℝ, E) ∞ (coord x₀ X) (extChartAt I x₀).source := by
    intro y hy
    have hy' : y ∈ domain (I := I) x₀ := by
      simpa only [domain_eq, extChartAt_source] using hy
    exact ((contMDiffAt_coord_iff x₀ hy').mpr (hX y)).contMDiffWithinAt
  exact (hcoord.comp (contMDiffOn_extChartAt_symm x₀)
    (fun _ hz => (extChartAt I x₀).map_target hz)).contDiffOn

/-- The coordinate representatives of an orthonormal pair are linearly independent. -/
theorem chartField_linearIndependent
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M)
    (X Y : (x : M) → TangentSpace I x) {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hXX : g.inner ((extChartAt I x₀).symm z)
      (X ((extChartAt I x₀).symm z)) (X ((extChartAt I x₀).symm z)) = 1)
    (hYY : g.inner ((extChartAt I x₀).symm z)
      (Y ((extChartAt I x₀).symm z)) (Y ((extChartAt I x₀).symm z)) = 1)
    (hXY : g.inner ((extChartAt I x₀).symm z)
      (X ((extChartAt I x₀).symm z)) (Y ((extChartAt I x₀).symm z)) = 0) :
    LinearIndependent ℝ ![chartField x₀ X z, chartField x₀ Y z] := by
  let y := (extChartAt I x₀).symm z
  have hy : y ∈ domain (I := I) x₀ := by
    simpa only [domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz
  let L := (triv (I := I) x₀).symmL ℝ y
  have hLX : L (chartField x₀ X z) = X y := lift_coord x₀ X hy
  have hLY : L (chartField x₀ Y z) = Y y := lift_coord x₀ Y hy
  apply linearIndependent_fin2.mpr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro hzero
    have hYzero : Y y = 0 := by rw [← hLY, hzero, map_zero]
    change g.inner y (Y y) (Y y) = 1 at hYY
    rw [hYzero, map_zero] at hYY
    norm_num at hYY
  · intro a heq
    have hvec : a • Y y = X y := by
      have h := congrArg L heq
      simpa only [map_smul, hLX, hLY] using h
    have he := congrArg (g.inner y (X y)) hvec
    change g.inner y (X y) (Y y) = 0 at hXY
    change g.inner y (X y) (X y) = 1 at hXX
    rw [map_smul, smul_eq_mul, hXY, hXX, mul_zero] at he
    norm_num at he

/-- The first directional derivative expressed in fixed coordinates. -/
theorem mvfderiv_chartField (x₀ : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (X : (x : M) → TangentSpace I x)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    mvfderiv I f ((extChartAt I x₀).symm z) (X ((extChartAt I x₀).symm z)) =
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) z (chartField x₀ X z) := by
  let φ := extChartAt I x₀
  have hx : φ.symm z ∈ φ.source := φ.map_target hz
  have hfc := Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
    x₀ hf
  have hfd : DifferentiableAt ℝ (f ∘ φ.symm) (φ (φ.symm z)) := by
    rw [φ.right_inv hz]
    exact (hfc.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).differentiableAt (by simp)
  rw [Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.mvfderiv_eq_fderiv_chart
    x₀ hx hfd (X (φ.symm z)), ← chartField_eq x₀ X hx, φ.right_inv hz]

/-- The Hessian correction consists of a coordinate Hessian and a fixed first-order term. -/
theorem hessian_chartField (x₀ : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (V : (x : M) → TangentSpace I x) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    mvfderiv I (fun y : M => mvfderiv I f y (X y)) ((extChartAt I x₀).symm z)
        (X ((extChartAt I x₀).symm z)) -
      mvfderiv I f ((extChartAt I x₀).symm z) (V ((extChartAt I x₀).symm z)) =
    fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) z
        (chartField x₀ X z) (chartField x₀ X z) +
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) z
        (fderiv ℝ (chartField x₀ X) z (chartField x₀ X z) - chartField x₀ V z) := by
  let φ := extChartAt I x₀
  let d : M → ℝ := fun y => mvfderiv I f y (X y)
  have hd : ContMDiff I 𝓘(ℝ, ℝ) ∞ d := fun y =>
    Submission.Obl.SphereFlow__connection_regularity.contMDiffAt_mvfderiv_apply (hf y) (hX y)
  have hfc := Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.contDiffOn_comp_extChartAt_symm
    x₀ hf
  have hfn : ContDiffAt ℝ ∞ (f ∘ φ.symm) z :=
    hfc.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hXn := (contDiffOn_chartField x₀ hX).contDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have he : (d ∘ φ.symm) =ᶠ[𝓝 z]
      fun q => fderiv ℝ (f ∘ φ.symm) q (chartField x₀ X q) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz] with q hq
    exact mvfderiv_chartField x₀ hf X hq
  rw [mvfderiv_chartField x₀ hd X hz, mvfderiv_chartField x₀ hf V hz,
    he.fderiv_eq, fderiv_clm_apply
      ((hfn.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (hXn.differentiableAt (by simp))]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
