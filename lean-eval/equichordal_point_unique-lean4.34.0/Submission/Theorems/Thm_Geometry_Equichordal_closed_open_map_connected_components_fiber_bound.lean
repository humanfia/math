import Submission.P2M.Sol_301958d614a848828a207b4a42cf7d43
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Set.Card

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.closed_open_map_connected_components_fiber_bound {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [PreconnectedSpace Y]
    (q : X → Y) (hclosed : IsClosedMap q) (hopen : IsOpenMap q) :
    (∀ x : X, q '' connectedComponent x = univ) ∧
    (∀ y : Y, Function.Surjective
      (fun x : q ⁻¹' {y} => ConnectedComponents.mk x.val)) ∧
    (∀ y : Y, (q ⁻¹' {y}).Finite →
      Finite (ConnectedComponents X) ∧
        Nat.card (ConnectedComponents X) ≤ (q ⁻¹' {y}).ncard) := by
  first
    | (revert X Y q hclosed hopen; exact @_root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution)
    | (revert X Y q hclosed hopen; exact no_implicit_lambda% _root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution)
    | (revert X Y q hclosed hopen; exact _root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution)
    | (apply _root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution <;> assumption)
    | exact _root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution
    | (intros; apply _root_.P2M_Sol_301958d614a848828a207b4a42cf7d43.solution <;> assumption)
