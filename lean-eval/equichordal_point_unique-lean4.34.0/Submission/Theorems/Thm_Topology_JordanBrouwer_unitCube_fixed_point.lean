import Submission.P2M.Sol_5e10b46d45734f24bb50d1b2a97cd44e
import Submission.Definitions.Def_Topology_JordanBrouwer_CubeFixedPointData

open Set Topology.JordanBrouwer
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.unitCube_fixed_point {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_cont : ContinuousOn g (unitCube d))
    (hg_maps : MapsTo g (unitCube d) (unitCube d)) :
    ∃ x ∈ unitCube d, g x = x := by
  first
    | (revert d g hg_cont hg_maps; exact @_root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution)
    | (revert d g hg_cont hg_maps; exact no_implicit_lambda% _root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution)
    | (revert d g hg_cont hg_maps; exact _root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution)
    | (apply _root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution <;> assumption)
    | exact _root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution
    | (intros; apply _root_.P2M_Sol_5e10b46d45734f24bb50d1b2a97cd44e.solution <;> assumption)
