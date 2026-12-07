import Submission.P2M.Sol_c5e52bdd5c4341db9b30c7b9edd59082
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData

open Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fixedLine_horn_retraction
    (D : FixedLineHornData) : Nonempty (HornRetraction D) := by
  first
    | (revert D; exact @_root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution)
    | (revert D; exact no_implicit_lambda% _root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution)
    | (revert D; exact _root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution)
    | (apply _root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution <;> assumption)
    | exact _root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution
    | (intros; apply _root_.P2M_Sol_c5e52bdd5c4341db9b30c7b9edd59082.solution <;> assumption)
