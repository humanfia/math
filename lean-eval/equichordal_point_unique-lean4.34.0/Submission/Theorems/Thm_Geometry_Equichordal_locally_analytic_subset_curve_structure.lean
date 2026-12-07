import Submission.P2M.Sol_f64c852a149946939275e8d12ceaa611
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.DiscreteSubset

open Filter Metric Set Topology
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.locally_analytic_subset_curve_structure {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Z : Set M)
    (hlocal : ∀ x : M, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x),
        (chartAt ℂ x).symm z ∈ Z ↔ f z = 0) :
    IsClosed Z ∧ IsClopen (interior Z) ∧ IsDiscrete (Z \ interior Z) := by
  first
    | (revert M Z hlocal; exact @_root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution)
    | (revert M Z hlocal; exact no_implicit_lambda% _root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution)
    | (revert M Z hlocal; exact _root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution)
    | (apply _root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution <;> assumption)
    | exact _root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution
    | (intros; apply _root_.P2M_Sol_f64c852a149946939275e8d12ceaa611.solution <;> assumption)
