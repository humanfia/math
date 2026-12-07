import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ChartMetricPackage

open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace ManifoldChart

open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]

set_option backward.isDefEq.respectTransparency false in
theorem chart_deriv (p : M) {σ : ℝ → M} {t : ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t) (ht : σ t ∈ (extChartAt I p).source) :
    deriv (fun r => extChartAt I p (σ r)) t =
      (triv (I := I) p).continuousLinearMapAt ℝ (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t 1) := by
  have hsrc : σ t ∈ (chartAt H p).source := by simpa only [extChartAt_source] using ht
  have he : mvfderiv I (extChartAt I p) (σ t) =
      (triv (I := I) p).continuousLinearMapAt ℝ (σ t) := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hsrc]
    rfl
  have hd := mvfderiv_comp_apply t (mdifferentiableAt_extChartAt hsrc) hσ (1 : ℝ)
  rw [he, mvfderiv_eq_fderiv] at hd
  exact hd

set_option backward.isDefEq.respectTransparency false in
theorem chart_metric_velocity (p : M) {σ : ℝ → M} {t : ℝ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) I σ t) (ht : σ t ∈ (extChartAt I p).source) :
    metricInChart (I := I) p (extChartAt I p (σ t))
      (deriv (fun r => extChartAt I p (σ r)) t)
      (deriv (fun r => extChartAt I p (σ r)) t) =
      inner ℝ (mfderiv 𝓘(ℝ, ℝ) I σ t 1) (mfderiv 𝓘(ℝ, ℝ) I σ t 1) := by
  have hdom : σ t ∈ domain (I := I) p := by
    simpa only [domain_eq, extChartAt_source] using ht
  rw [metricInChart_apply p hdom, chart_deriv p hσ ht]
  simp only [metric_apply, lift, (triv (I := I) p).symmL_continuousLinearMapAt hdom]

set_option backward.isDefEq.respectTransparency false in
theorem inverse_chart_metric_velocity (p : M) {σ : ℝ → E} {t : ℝ}
    (hσ : DifferentiableAt ℝ σ t) (ht : σ t ∈ (extChartAt I p).target) :
    inner ℝ
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => (extChartAt I p).symm (σ r)) t 1)
      (mfderiv 𝓘(ℝ, ℝ) I (fun r => (extChartAt I p).symm (σ r)) t 1) =
      metricInChart (I := I) p (σ t) (deriv σ t) (deriv σ t) := by
  have hinv := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target p).mem_nhds ht)).mdifferentiableAt (by simp)
  have hη : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r => (extChartAt I p).symm (σ r)) t :=
    hinv.comp t hσ.mdifferentiableAt
  have he : (fun r => extChartAt I p ((extChartAt I p).symm (σ r))) =ᶠ[𝓝 t] σ := by
    filter_upwards [hσ.continuousAt ((isOpen_extChartAt_target p).mem_nhds ht)] with r hr
    exact (extChartAt I p).right_inv hr
  have hm := chart_metric_velocity p hη ((extChartAt I p).map_target ht)
  rw [(extChartAt I p).right_inv ht, he.deriv_eq] at hm
  exact hm.symm

/-- Length is unchanged when a C1 manifold curve in one chart is written in coordinates. -/
theorem chart_length (p : M) {σ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) (extChartAt I p).source) :
    (∫ t in a..b, Real.sqrt (metricInChart (I := I) p (extChartAt I p (σ t))
      (deriv (fun r => extChartAt I p (σ r)) t)
      (deriv (fun r => extChartAt I p (σ r)) t))) =
      ∫ t in a..b, Real.sqrt
        (inner ℝ (mfderiv 𝓘(ℝ, ℝ) I σ t 1) (mfderiv 𝓘(ℝ, ℝ) I σ t 1)) := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  exact congrArg Real.sqrt (chart_metric_velocity p
    ((hσ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp))
    (himage ⟨ht.1.le, ht.2.le⟩))

/-- Length is unchanged when a coordinate competitor is mapped back to the manifold. -/
theorem inverse_chart_length (p : M) {σ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContDiffOn ℝ 1 σ (Icc a b))
    (himage : MapsTo σ (Icc a b) (extChartAt I p).target) :
    (∫ t in a..b, Real.sqrt
      (inner ℝ
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => (extChartAt I p).symm (σ r)) t 1)
        (mfderiv 𝓘(ℝ, ℝ) I (fun r => (extChartAt I p).symm (σ r)) t 1))) =
      ∫ t in a..b, Real.sqrt (metricInChart (I := I) p (σ t) (deriv σ t) (deriv σ t)) := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  exact congrArg Real.sqrt (inverse_chart_metric_velocity p
    ((hσ.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by simp))
    (himage ⟨ht.1.le, ht.2.le⟩))

end ManifoldChart
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
