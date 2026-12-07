import Submission.P2M.Sol_270012474f51410abcdff066793ab6d0
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Maps.Basic

open Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isClosedMap_image_closed_discrete {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y) (hq : IsClosedMap q) (S : Set X)
    (hclosed : IsClosed S) (hdiscrete : IsDiscrete S) :
    IsClosed (q '' S) ∧ IsDiscrete (q '' S) := by
  first
    | (revert X Y q hq S hclosed hdiscrete; exact @_root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution)
    | (revert X Y q hq S hclosed hdiscrete; exact no_implicit_lambda% _root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution)
    | (revert X Y q hq S hclosed hdiscrete; exact _root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution)
    | (apply _root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution <;> assumption)
    | exact _root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution
    | (intros; apply _root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution <;> assumption)
