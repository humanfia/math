import Submission.P2M.Sol_be33a365e5404a3ca7606f8e8ca600ac
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Basic

open Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_finite_map_derivedSet_image {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] (p : X → Y) (hp : IsProperMap p)
    (hfinite : ∀ y, (p ⁻¹' {y}).Finite) (S : Set X) :
    derivedSet (p '' S) = p '' derivedSet S := by
  first
    | (revert X Y p hp hfinite S; exact @_root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution)
    | (revert X Y p hp hfinite S; exact no_implicit_lambda% _root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution)
    | (revert X Y p hp hfinite S; exact _root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution)
    | (apply _root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution <;> assumption)
    | exact _root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution
    | (intros; apply _root_.P2M_Sol_be33a365e5404a3ca7606f8e8ca600ac.solution <;> assumption)
