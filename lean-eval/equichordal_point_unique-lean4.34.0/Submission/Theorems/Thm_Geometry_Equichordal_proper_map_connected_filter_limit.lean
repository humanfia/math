import Submission.P2M.Sol_5fda124a8f9049c6b62ee08a53a712b6
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular

open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_map_connected_filter_limit {X Y : Type*}
    [TopologicalSpace X] [T3Space X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (y : Y)
    (hfinite : (p ⁻¹' {y}).Finite)
    (l : Filter X) [l.NeBot]
    (hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (htendsto : Tendsto p l (𝓝 y)) :
    ∃ x, p x = y ∧ l ≤ 𝓝 x := by
  first
    | (revert X Y p hp y hfinite l hconnected htendsto; exact @_root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution)
    | (revert X Y p hp y hfinite l hconnected htendsto; exact no_implicit_lambda% _root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution)
    | (revert X Y p hp y hfinite l hconnected htendsto; exact _root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution)
    | (apply _root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution <;> assumption)
    | exact _root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution
    | (intros; apply _root_.P2M_Sol_5fda124a8f9049c6b62ee08a53a712b6.solution <;> assumption)
