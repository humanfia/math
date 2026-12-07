import Submission.P2M.Sol_fce00c784b5045259fdc4ed2dc990462
import Mathlib.Topology.Connected.Clopen

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isPreconnected_of_dense_nonseparating_complement {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (s : Set X) (hdense : Dense s)
    (hlocal : ∀ x ∉ s, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ s)) :
    IsPreconnected s := by
  first
    | (revert X s hdense hlocal; exact @_root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution)
    | (revert X s hdense hlocal; exact no_implicit_lambda% _root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution)
    | (revert X s hdense hlocal; exact _root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution)
    | (apply _root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution <;> assumption)
    | exact _root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution
    | (intros; apply _root_.P2M_Sol_fce00c784b5045259fdc4ed2dc990462.solution <;> assumption)
