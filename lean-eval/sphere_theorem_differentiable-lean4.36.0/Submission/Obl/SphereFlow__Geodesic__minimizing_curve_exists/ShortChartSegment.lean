import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ChartCurves
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.RiemannianLocality
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CoordinateSegment

open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace ManifoldChart

open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

/-- A sufficiently short portion of a metric segment is a coordinate minimizing segment.
Near-minimal manifold competitors remain in the chart by their length bound. -/
theorem coordinate_segment_of_short_interval
    {γ : ℝ → M} {L a b R : ℝ} (hγ : Continuous γ)
    (hd : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      dist (γ s) (γ t) = |s - t|)
    (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ L) (p : M) (hR : 0 < R)
    (hball : Metric.ball p R ⊆ (extChartAt I p).source)
    (hnear : ∀ r ∈ Icc a b, dist (γ r) p < R / 3)
    (hshort : b - a < R / 3) :
    CoordinateLength.IsSegment (metricInChart (I := I) p) (extChartAt I p).target
      (fun t => extChartAt I p (γ (a + t))) (b - a) := by
  have hshift {u : ℝ} (hu : u ∈ Icc 0 (b - a)) : a + u ∈ Icc a b :=
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hshiftL {u : ℝ} (hu : u ∈ Icc 0 (b - a)) : a + u ∈ Icc 0 L :=
    ⟨ha.trans (hshift hu).1, (hshift hu).2.trans hb⟩
  have hsource (r : ℝ) (hr : r ∈ Icc a b) : γ r ∈ (extChartAt I p).source :=
    hball (show dist (γ r) p < R by linarith [hnear r hr])
  have hdist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b - a) :
      dist (γ (a + s)) (γ (a + t)) = t - s := by
    rw [hd _ (hshiftL ⟨hs, hst.trans ht⟩) _ (hshiftL ⟨hs.trans hst, ht⟩)]
    rw [show a + s - (a + t) = -(t - s) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hst)]
  constructor
  · apply (contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).continuousOn.comp
      (hγ.comp (continuous_const.add continuous_id)).continuousOn
    intro u hu
    change γ (a + u) ∈ (chartAt H p).source
    simpa only [extChartAt_source] using hsource (a + u) (hshift hu)
  · intro s t hs hst ht C
    let η : ℝ → M := fun u => (extChartAt I p).symm (C.curve u)
    have hη : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc C.a C.b) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).comp C.smooth.contMDiffOn C.image
    have hη0 : η C.a = γ (a + s) := by
      change (extChartAt I p).symm (C.curve C.a) = _
      rw [C.initial]
      exact (extChartAt I p).left_inv (hsource (a + s) (hshift ⟨hs, hst.trans ht⟩))
    have hη1 : η C.b = γ (a + t) := by
      change (extChartAt I p).symm (C.curve C.b) = _
      rw [C.terminal]
      exact (extChartAt I p).left_inv (hsource (a + t) (hshift ⟨hs.trans hst, ht⟩))
    have hlen : (∫ u in C.a..C.b, ‖mfderiv 𝓘(ℝ, ℝ) I η u 1‖) =
        C.length (metricInChart (I := I) p) := by
      simp only [norm_eq_sqrt_real_inner]
      exact inverse_chart_length p C.ordered C.smooth C.image
    have h := dist_le_integral_norm_mfderiv C.ordered hη
    rw [hη0, hη1, hdist hs hst ht, hlen] at h
    exact h
  · intro s t hs hst ht δ hδ
    let ε := min δ (R / 3)
    have hε : 0 < ε := lt_min hδ (by positivity)
    obtain ⟨σ, hσ, hσ0, hσ1, hlen⟩ := exists_short_competitor (I := I)
      (γ (a + s)) (γ (a + t)) hε
    rw [hdist hs hst ht] at hlen
    have hσball : MapsTo σ (Icc 0 1) (Metric.ball p R) := by
      apply short_competitor_in_ball zero_le_one hσ.contMDiffOn
      rw [hσ0]
      have hstart := hnear (a + s) (hshift ⟨hs, hst.trans ht⟩)
      have hεR : ε ≤ R / 3 := min_le_right _ _
      linarith
    have hσsource : MapsTo σ (Icc 0 1) (extChartAt I p).source :=
      fun u hu => hball (hσball hu)
    have hσchart : ContDiffOn ℝ 1 (fun u => extChartAt I p (σ u)) (Icc 0 1) := by
      apply ContMDiffOn.contDiffOn
      apply contMDiffOn_extChartAt.comp hσ.contMDiffOn
      intro u hu
      change σ u ∈ (chartAt H p).source
      simpa only [extChartAt_source] using hσsource hu
    let C : CoordinateLength.Competitor (extChartAt I p).target
        (extChartAt I p (γ (a + s))) (extChartAt I p (γ (a + t))) :=
      { curve := fun u => extChartAt I p (σ u)
        a := 0
        b := 1
        ordered := zero_le_one
        smooth := hσchart
        image := fun u hu => (extChartAt I p).map_source (hσsource hu)
        initial := congrArg (extChartAt I p) hσ0
        terminal := congrArg (extChartAt I p) hσ1 }
    refine ⟨C, ?_⟩
    have heq : C.length (metricInChart (I := I) p) =
        ∫ u in (0 : ℝ)..1, ‖mfderiv 𝓘(ℝ, ℝ) I σ u 1‖ := by
      simp only [norm_eq_sqrt_real_inner]
      exact chart_length p zero_le_one hσ.contMDiffOn hσsource
    rw [heq]
    have hεδ : ε ≤ δ := min_le_left _ _
    linarith

end ManifoldChart
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
