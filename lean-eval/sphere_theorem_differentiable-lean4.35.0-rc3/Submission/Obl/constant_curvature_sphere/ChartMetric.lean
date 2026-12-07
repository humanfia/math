import Submission.Obl.constant_curvature_sphere.ChartCurvature

open Bundle CovariantDerivative VectorField LeanEval.Geometry.SphereTheorem Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere
namespace ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The metric written in the coordinate-constant tangent frame. -/
noncomputable def metric (x₀ x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((triv (I := I) x₀).symmL ℝ x) ((triv (I := I) x₀).symmL ℝ x)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem metric_apply (x₀ x : M) (v w : E) :
    metric (I := I) x₀ x v w = inner ℝ (lift (I := I) x₀ (fun _ ↦ v) x) (lift (I := I) x₀ (fun _ ↦ w) x) := rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem metric_symm (x₀ x : M) (v w : E) :
    metric (I := I) x₀ x v w = metric (I := I) x₀ x w v := by
  simp only [metric_apply]
  exact real_inner_comm _ _

omit [CompleteSpace E] [I.Boundaryless] in
theorem contMDiffOn_metric (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (metric (I := I) x₀) (domain (I := I) x₀) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_clm_of_apply
  intro v
  apply contMDiffAt_clm_of_apply
  intro w
  exact (contMDiffOn_inner_fields (open_domain (I := I) x₀)
    (contMDiffOn_lift_const x₀ v) (contMDiffOn_lift_const x₀ w)).contMDiffAt
      ((open_domain (I := I) x₀).mem_nhds hx)

noncomputable def metricInChart (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  metric (I := I) x₀ ((extChartAt I x₀).symm z)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem metricInChart_apply (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀) :
    metricInChart (I := I) x₀ (extChartAt I x₀ x) = metric (I := I) x₀ x := by
  unfold metricInChart
  rw [(extChartAt I x₀).left_inv (by simpa only [extChartAt_source, domain_eq] using hx)]

theorem contDiffOn_metricInChart (x₀ : M) :
    ContDiffOn ℝ ∞ (metricInChart (I := I) x₀) (extChartAt I x₀).target := by
  apply ContMDiffOn.contDiffOn
  apply (contMDiffOn_metric x₀).comp (contMDiffOn_extChartAt_symm (I := I) x₀)
  intro z hz
  simpa only [mem_preimage, domain_eq, extChartAt_source] using (extChartAt I x₀).map_target hz

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

omit [CompleteSpace E] [ContMDiffCovariantDerivative cov ∞] in
/-- Metric compatibility in coordinate components. -/
theorem metricInChart_compatible (hmet : IsMetricCompatible cov) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (h k v : E) :
    fderiv ℝ (fun y ↦ metricInChart (I := I) x₀ y k v) z h =
      metricInChart (I := I) x₀ z (gammaInChart cov x₀ z h k) v +
        metricInChart (I := I) x₀ z k (gammaInChart cov x₀ z h v) := by
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ domain (I := I) x₀ := by
    simpa only [domain_eq, extChartAt_source, x] using (extChartAt I x₀).map_target hz
  have hs (w : E) := contMDiffOn_lift_const (I := I) x₀ w
  have hd := metricCompatible_on cov hmet (open_domain (I := I) x₀) (hs k) (hs v) hx
    (lift x₀ (fun _ ↦ h) x)
  have hf := (contMDiffOn_inner_fields (open_domain (I := I) x₀) (hs k) (hs v)).contMDiffAt
    ((open_domain (I := I) x₀).mem_nhds hx)
  rw [mvfderiv_lift_const x₀ hx (hf.mdifferentiableAt (by simp))] at hd
  change fderiv ℝ (fun y ↦ metricInChart (I := I) x₀ y k v) (extChartAt I x₀ x) h = _ at hd
  rw [show extChartAt I x₀ x = z from (extChartAt I x₀).right_inv hz] at hd
  rw [hd]
  change _ = metric (I := I) x₀ x (gamma cov x₀ x h k) v +
    metric (I := I) x₀ x k (gamma cov x₀ x h v)
  simp only [metric_apply, gamma_apply cov x₀ hx, coord, lift,
    (triv (I := I) x₀).symmL_continuousLinearMapAt hx]

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The constant-curvature identity becomes the usual differential identity for Christoffel
coefficients on the chart target. -/
theorem gammaInChart_round
    (hR : ∀ X Y Z : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I I.tangent ∞ (T% Z) → ∀ x,
        curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (h k v : E) :
    fderiv ℝ (fun y ↦ gammaInChart cov x₀ y k v) z h -
      fderiv ℝ (fun y ↦ gammaInChart cov x₀ y h v) z k +
      gammaInChart cov x₀ z h (gammaInChart cov x₀ z k v) -
      gammaInChart cov x₀ z k (gammaInChart cov x₀ z h v) =
      metricInChart (I := I) x₀ z k v • h - metricInChart (I := I) x₀ z h v • k := by
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ domain (I := I) x₀ := by
    simpa only [domain_eq, extChartAt_source, x] using (extChartAt I x₀).map_target hz
  have hs (w : E) := contMDiffOn_lift_const (I := I) x₀ w
  have hr := curv_eq_round_on cov hR (open_domain (I := I) x₀) (hs h) (hs k) (hs v) hx
  have hc := coord_curv_lift cov x₀ hx h k v
  simp only [coord, hr, map_sub, map_smul, lift,
    (triv (I := I) x₀).continuousLinearMapAt_symmL hx] at hc
  rw [show extChartAt I x₀ x = z from (extChartAt I x₀).right_inv hz] at hc
  exact hc.symm

end ChartConnection
end Submission.Obl.constant_curvature_sphere
