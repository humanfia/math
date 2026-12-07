import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Bridge
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Midpoint
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CompactSegment

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [CompactSpace M]

include I

/-- A compact Riemannian manifold contains a continuous unit-speed metric segment
between any distinct endpoints. -/
theorem exists_unit_metric_segment (x y : M) (hxy : x ≠ y) :
    ∃ γ : ℝ → M, Continuous γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y),
        dist (γ s) (γ t) = |s - t| := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  obtain ⟨η, hη, hη0, hη1, hηd⟩ := exists_metric_segment_real
    (fun x y r hr hrd => exists_exact_split (I := I) x y hr hrd) x y
  refine ⟨fun t => η (t / dist x y), hη.comp (continuous_id.div_const _), ?_, ?_, ?_⟩
  · simpa using hη0
  · simpa [hd.ne'] using hη1
  · intro s hs t ht
    have hdiv {u : ℝ} (hu : u ∈ Icc 0 (dist x y)) : u / dist x y ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hu.1 hd.le, (div_le_one hd).mpr hu.2⟩
    rw [hηd _ (hdiv hs) _ (hdiv ht), ← sub_div, abs_div, abs_of_pos hd]
    field_simp

end Metric

section ExplicitMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The topological and metric part of minimizing-geodesic existence, for the exact
metric and weak smoothness hypotheses of the frozen statement. -/
theorem exists_continuous_minimizer
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (hh : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => h.inner x (X x) (Y x)))
    (x y : M) (hxy : x ≠ y) :
    ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧ Continuous γ ∧ γ 0 = x ∧ γ L = y ∧
      ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        metricEDist h (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    continuousBundle_of_weak h hh
  letI : MetricSpace M := metricSpaceOfRiemannian I M
  letI : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  obtain ⟨γ, hγ, h0, hL, hd⟩ := exists_unit_metric_segment (I := I) x y hxy
  refine ⟨dist x y, γ, dist_pos.mpr hxy, hγ, h0, hL, ?_⟩
  intro s hs t ht
  change edist (γ s) (γ t) = ENNReal.ofReal |s - t|
  rw [edist_dist, hd s hs t ht]

end ExplicitMetric

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
