import Submission.P2M.Sol_e55e0602a2d548a797a10c739d3852e5
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.openPartialHomeomorph_map_filter_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (F G : Filter X)
    (hF : e.source ∈ F) (hG : e.source ∈ G) :
    Filter.map e F = Filter.map e G ↔ F = G := by
  first
    | (revert X Y e F G hF hG; exact @_root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution)
    | (revert X Y e F G hF hG; exact no_implicit_lambda% _root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution)
    | (revert X Y e F G hF hG; exact _root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution)
    | (apply _root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution <;> assumption)
    | exact _root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution
    | (intros; apply _root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution <;> assumption)
