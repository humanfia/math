import Submission.P2M.Sol_b958a903a1cc4023a94f682f4e3cee4b
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset

open Filter Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.continuous_map_precompact_connected_filter_limit {X Y : Type*} [TopologicalSpace X] [T3Space X]
    [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (l : Filter X) [l.NeBot]
    (hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (K : Set X) (hK : IsCompact K) (hKl : K ∈ l)
    (y : Y) (hfiber : IsDiscrete (p ⁻¹' {y}))
    (hlimit : Tendsto p l (𝓝 y)) :
    ∃! x : X, p x = y ∧ l ≤ 𝓝 x := by
  first
    | (revert X Y p hp l hconnected K hK hKl y hfiber hlimit; exact @_root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution)
    | (revert X Y p hp l hconnected K hK hKl y hfiber hlimit; exact no_implicit_lambda% _root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution)
    | (revert X Y p hp l hconnected K hK hKl y hfiber hlimit; exact _root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution)
    | (apply _root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution <;> assumption)
    | exact _root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution
    | (intros; apply _root_.P2M_Sol_b958a903a1cc4023a94f682f4e3cee4b.solution <;> assumption)
