import Submission.Obl.constant_curvature_sphere.ChartMetric
import Submission.Obl.SphereFlow__connection_regularity.Metric

open Bundle CovariantDerivative Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Evaluation on fixed vectors commutes with differentiating a bilinear form. -/
theorem fderiv_bilinear_const
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F →L[ℝ] F →L[ℝ] ℝ} {z : E} (hg : DifferentiableAt ℝ g z)
    (a : E) (b c : F) :
    fderiv ℝ (fun y => g y b c) z a = fderiv ℝ g z a b c := by
  have h₁ := hg.hasFDerivAt.clm_apply (hasFDerivAt_const b z)
  have h₂ := h₁.clm_apply (hasFDerivAt_const c z)
  rw [h₂.fderiv]
  simp

namespace ManifoldChart

open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem metric_symmetric (p : M) (z : E) (a b : E) :
    metricInChart (I := I) p z a b = metricInChart (I := I) p z b a :=
  metric_symm p ((extChartAt I p).symm z) a b

theorem metric_positive (p : M) {z : E} (hz : z ∈ (extChartAt I p).target)
    (v : E) (hv : v ≠ 0) : 0 < metricInChart (I := I) p z v v := by
  let x := (extChartAt I p).symm z
  have hx : x ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source, x] using (extChartAt I p).map_target hz
  change 0 < inner ℝ ((triv (I := I) p).symmL ℝ x v) ((triv (I := I) p).symmL ℝ x v)
  apply real_inner_self_pos.mpr
  intro heq
  apply hv
  have he := congrArg ((triv (I := I) p).continuousLinearMapAt ℝ x) heq
  simpa only [(triv (I := I) p).continuousLinearMapAt_symmL hx, map_zero] using he

/-- The Levi-Civita connection supplies smooth symmetric compatible coordinate coefficients. -/
theorem exists_compatible_connection (p : M) :
    ∃ Γ : E → E →L[ℝ] E →L[ℝ] E,
      ContDiffOn ℝ ∞ Γ (extChartAt I p).target ∧
      (∀ z ∈ (extChartAt I p).target, ∀ a b, Γ z a b = Γ z b a) ∧
      ∀ z ∈ (extChartAt I p).target, ∀ a b c,
        fderiv ℝ (metricInChart (I := I) p) z a b c =
          metricInChart (I := I) p z (Γ z a b) c +
          metricInChart (I := I) p z b (Γ z a c) := by
  let cov := leviCivitaConnection I M
  letI : ContMDiffCovariantDerivative cov ∞ :=
    Submission.Obl.SphereFlow__connection_regularity.contMDiffCovariantDerivative_of_leviCivita
      (isLeviCivitaConnection_leviCivitaConnection I)
  refine ⟨gammaInChart cov p, contDiffOn_gammaInChart cov p, ?_, ?_⟩
  · intro z hz a b
    apply gamma_symmetric cov (torsion_leviCivitaConnection_eq_zero I) p
    simpa only [domain_eq, extChartAt_source] using (extChartAt I p).map_target hz
  · intro z hz a b c
    have hg := ((contDiffOn_metricInChart (I := I) p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by simp)
    rw [← fderiv_bilinear_const hg a b c]
    exact metricInChart_compatible cov
      (Submission.Seed.SphereBridge.isMetricCompatible_leviCivitaConnection (I := I)) p hz a b c

end ManifoldChart
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
