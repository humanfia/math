import Submission.P2M.Sol_d990450385844ab2b92839d9de6b0f5e
import Mathlib.Topology.LocalAtTarget

open Set TopologicalSpace Topology

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isProperMap_iff_restrictPreimage_of_isOpenCover {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (U : I → Opens Y) (hU : IsOpenCover U) :
    IsProperMap f ↔ ∀ i, IsProperMap ((U i).1.restrictPreimage f) := by
  first
    | (revert X Y I f hf U hU; exact @_root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution)
    | (revert X Y I f hf U hU; exact no_implicit_lambda% _root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution)
    | (revert X Y I f hf U hU; exact _root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution)
    | (apply _root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution <;> assumption)
    | exact _root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution
    | (intros; apply _root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution <;> assumption)
