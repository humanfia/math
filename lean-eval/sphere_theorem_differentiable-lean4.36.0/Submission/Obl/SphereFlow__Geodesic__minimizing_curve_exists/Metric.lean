import Mathlib

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology Bundle ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- The infinite-radius ball is clopen, so all distances in a connected emetric space are finite. -/
theorem edist_ne_top_of_preconnected {X : Type*} [PseudoEMetricSpace X]
    [PreconnectedSpace X] (x y : X) : edist x y ≠ ⊤ := by
  have h : Metric.eball y ⊤ = Set.univ :=
    IsClopen.eq_univ ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩ ⟨y, by simp⟩
  have hx : x ∈ Metric.eball y ⊤ := by rw [h]; trivial
  exact ne_of_lt hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [T3Space M] [PreconnectedSpace M]

/-- The Riemannian distance of a connected manifold is finite. -/
theorem riemannianEDist_ne_top (x y : M) : riemannianEDist I x y ≠ ⊤ := by
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  exact edist_ne_top_of_preconnected x y

/-- The metric associated to a continuous Riemannian metric on a connected manifold.
Its topology is definitionally the original manifold topology. -/
noncomputable abbrev metricSpaceOfRiemannian : MetricSpace M :=
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  EMetricSpace.toMetricSpace (edist_ne_top_of_preconnected (X := M))

/-- The new metric's distance is the real value of Mathlib's Riemannian extended distance. -/
theorem dist_metricSpaceOfRiemannian (x y : M) :
    @dist M (metricSpaceOfRiemannian I M).toDist x y = (riemannianEDist I x y).toReal := rfl

/-- Compactness and completeness transfer to the metric without changing the topology. -/
theorem compact_complete_metricSpaceOfRiemannian [CompactSpace M] :
    letI : MetricSpace M := metricSpaceOfRiemannian I M
    CompactSpace M ∧ CompleteSpace M := by
  letI : MetricSpace M := metricSpaceOfRiemannian I M
  exact ⟨inferInstance, inferInstance⟩

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
