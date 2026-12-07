import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ShortChartSegment
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.LocalIntervals
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.EuclideanRegularityGeneral

open Bundle Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace ManifoldChart

open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

/-- Each point of a metric segment has a closed relative neighborhood on which the segment
agrees with a global smooth manifold curve of unit speed. -/
theorem exists_local_smooth_unit_representative
    {γ : ℝ → M} {L τ : ℝ} (hL : 0 < L) (hγ : Continuous γ)
    (hd : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
      dist (γ s) (γ t) = |s - t|) (hτ : τ ∈ Icc 0 L) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ τ ∈ Icc a b ∧
      Icc a b ∈ 𝓝[Icc (0 : ℝ) L] τ ∧
      ∃ c : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ EqOn c γ (Icc a b) ∧
        ∀ t ∈ Icc a b, inner ℝ
          (mfderiv 𝓘(ℝ, ℝ) I c t 1) (mfderiv 𝓘(ℝ, ℝ) I c t 1) = 1 := by
  let p := γ τ
  have hsrc : (extChartAt I p).source ∈ 𝓝 p := by
    simpa only [extChartAt_source] using (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hsrc
  obtain ⟨a, b, ha, hab, hb, hτab, hn, hnear, hshort⟩ := exists_short_closed_interval hL hτ hR
  have hsource (r : ℝ) (hr : r ∈ Icc a b) : γ r ∈ (extChartAt I p).source := by
    apply hball
    change dist (γ r) (γ τ) < R
    rw [hd r ⟨ha.trans hr.1, hr.2.trans hb⟩ τ hτ]
    linarith [hnear r hr]
  have Hseg := coordinate_segment_of_short_interval (I := I) hγ hd hab.le ha hb p hR hball
    (fun r hr => by
      change dist (γ r) (γ τ) < R / 3
      rw [hd r ⟨ha.trans hr.1, hr.2.trans hb⟩ τ hτ]
      exact hnear r hr) hshort
  obtain ⟨Γ, hΓ, hΓsymm, hcompat⟩ := exists_compatible_connection (I := I) p
  obtain ⟨cE, hcE, heqE, hcEU, hunitE⟩ := CoordinateSpray.segment_smooth_extension_general
    (metricInChart (I := I) p) Γ (isOpen_extChartAt_target p) (contDiffOn_metricInChart p)
    hΓ (fun z _ => metric_symmetric p z) (fun z hz => metric_positive p hz)
    hΓsymm hcompat Hseg (sub_pos.mpr hab)
  let c : ℝ → M := fun t => (extChartAt I p).symm (cE (t - a))
  have hshift : ContDiff ℝ ∞ (fun t => cE (t - a)) :=
    hcE.comp (contDiff_id.sub contDiff_const)
  have hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c := by
    intro t
    apply ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hcEU (t - a)))).comp t
    exact hshift.contMDiff t
  have hparam {t : ℝ} (ht : t ∈ Icc a b) : t - a ∈ Icc 0 (b - a) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨a, b, ha, hab, hb, hτab, hn, c, hc, ?_, ?_⟩
  · intro t ht
    change (extChartAt I p).symm (cE (t - a)) = γ t
    rw [heqE (hparam ht)]
    change (extChartAt I p).symm (extChartAt I p (γ (a + (t - a)))) = γ t
    rw [show a + (t - a) = t by ring]
    exact (extChartAt I p).left_inv (hsource t ht)
  · intro t ht
    have hder : deriv (fun r => cE (r - a)) t = deriv cE (t - a) := by
      have h := (hcE.differentiable (by simp) (t - a)).hasDerivAt.scomp t
        ((hasDerivAt_id t).sub_const a)
      simpa only [Function.comp_def, id_eq, one_smul] using h.deriv
    have hv := inverse_chart_metric_velocity (I := I) p
      (hshift.differentiable (by simp) t) (hcEU (t - a))
    rw [hder] at hv
    exact hv.trans (hunitE (t - a) (hparam ht))

end ManifoldChart
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
