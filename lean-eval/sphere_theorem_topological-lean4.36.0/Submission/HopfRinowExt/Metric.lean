import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic

open scoped ENNReal

namespace Submission.Metric

theorem edist_ne_top_of_connected {M : Type*} [EMetricSpace M] [ConnectedSpace M]
    (x y : M) : edist x y ≠ ⊤ := by
  have hball : Metric.eball x (⊤ : ℝ≥0∞) = Set.univ :=
    IsClopen.eq_univ
      (⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩ : IsClopen (Metric.eball x ⊤))
      ⟨x, by simp⟩
  have hy : y ∈ Metric.eball x (⊤ : ℝ≥0∞) := by simp [hball]
  exact ne_of_lt (by simpa [edist_comm] using Metric.mem_eball.mp hy)

@[reducible]
noncomputable def metricSpaceOfConnected (M : Type*) [EMetricSpace M] [ConnectedSpace M] :
    MetricSpace M :=
  EMetricSpace.toMetricSpace edist_ne_top_of_connected

theorem edist_eq_enorm_dist {M : Type*} [EMetricSpace M] [ConnectedSpace M] (x y : M) :
    letI := metricSpaceOfConnected M
    edist x y = ENNReal.ofReal (dist x y) := by
  letI := metricSpaceOfConnected M
  exact edist_dist x y

theorem dist_eq_toReal_edist {M : Type*} [EMetricSpace M] [ConnectedSpace M] (x y : M) :
    letI := metricSpaceOfConnected M
    dist x y = (edist x y).toReal := by
  letI := metricSpaceOfConnected M
  exact dist_edist x y

end Submission.Metric
