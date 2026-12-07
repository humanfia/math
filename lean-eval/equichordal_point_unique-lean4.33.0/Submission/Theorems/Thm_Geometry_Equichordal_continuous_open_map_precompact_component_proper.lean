import Submission.P2M.Sol_bf2019a76842486cac5921d3486b1f4a
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Compactness.LocallyCompact

open Set Topology Function TopologicalSpace
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.continuous_open_map_precompact_component_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : X → Y) (hf : Continuous f) (hfo : IsOpenMap f)
    (U : Opens Y) (hU : IsConnected (U : Set Y))
    (x : X) (hx : f x ∈ U)
    (hcompact : IsCompact (closure (connectedComponentIn (f ⁻¹' U) x))) :
    ∃ V : Opens X, (V : Set X) = connectedComponentIn (f ⁻¹' U) x ∧
      IsConnected (V : Set X) ∧
      ∃ g : V → U, (∀ y, (g y : Y) = f y) ∧
        IsProperMap g ∧ IsOpenMap g ∧ Surjective g := by
  first
    | (revert X Y f hf hfo U hU x hx hcompact; exact @_root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution)
    | (revert X Y f hf hfo U hU x hx hcompact; exact no_implicit_lambda% _root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution)
    | (revert X Y f hf hfo U hU x hx hcompact; exact _root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution)
    | (apply _root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution <;> assumption)
    | exact _root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution
    | (intros; apply _root_.P2M_Sol_bf2019a76842486cac5921d3486b1f4a.solution <;> assumption)
