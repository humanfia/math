import Submission.P2M.Sol_515a13a7b66a4f8286faa0f5160bc521
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Complex.Basic

open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_map_punctured_curve_limit {M X Y : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace X] [T3Space X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (y : Y)
    (hfinite : (p ⁻¹' {y}).Finite)
    (F : M → X) (a : M)
    (hF : ∀ᶠ z in 𝓝[≠] a, ContinuousAt F z)
    (hbase : Tendsto (p ∘ F) (𝓝[≠] a) (𝓝 y)) :
    ∃! x, p x = y ∧ Tendsto F (𝓝[≠] a) (𝓝 x) := by
  first
    | (revert M X Y p hp y hfinite F a hF hbase; exact @_root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution)
    | (revert M X Y p hp y hfinite F a hF hbase; exact no_implicit_lambda% _root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution)
    | (revert M X Y p hp y hfinite F a hF hbase; exact _root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution)
    | (apply _root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution <;> assumption)
    | exact _root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution
    | (intros; apply _root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution <;> assumption)
