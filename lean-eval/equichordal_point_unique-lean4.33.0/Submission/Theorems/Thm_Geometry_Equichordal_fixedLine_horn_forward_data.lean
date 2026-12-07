import Submission.P2M.Sol_526333cd3cf6433594128a6052ca13d6
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData

open Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fixedLine_horn_forward_data
    (D : FixedLineHornData) : Nonempty (HornForwardData D) := by
  first
    | (revert D; exact @_root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution)
    | (revert D; exact no_implicit_lambda% _root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution)
    | (revert D; exact _root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution)
    | (apply _root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution <;> assumption)
    | exact _root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution
    | (intros; apply _root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution <;> assumption)
