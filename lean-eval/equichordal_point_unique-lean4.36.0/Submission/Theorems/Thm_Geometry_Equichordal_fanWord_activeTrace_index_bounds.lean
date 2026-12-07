import Submission.P2M.Sol_362733852748493797c69df0869d3d75
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_activeTrace_index_bounds (w : List Bool) :
    (fanWordIndex 0 w).natAbs ≤ 2 * ((fanWordActiveTrace w).length + 1) ∧
    ∀ k ∈ fanWordActiveTrace w,
      k.natAbs ≤ 2 * (fanWordActiveTrace w).length ∧ k ≠ 0 := by
  first
    | (revert w; exact @_root_.P2M_Sol_362733852748493797c69df0869d3d75.solution)
    | (revert w; exact no_implicit_lambda% _root_.P2M_Sol_362733852748493797c69df0869d3d75.solution)
    | (revert w; exact _root_.P2M_Sol_362733852748493797c69df0869d3d75.solution)
    | (apply _root_.P2M_Sol_362733852748493797c69df0869d3d75.solution <;> assumption)
    | exact _root_.P2M_Sol_362733852748493797c69df0869d3d75.solution
    | (intros; apply _root_.P2M_Sol_362733852748493797c69df0869d3d75.solution <;> assumption)
