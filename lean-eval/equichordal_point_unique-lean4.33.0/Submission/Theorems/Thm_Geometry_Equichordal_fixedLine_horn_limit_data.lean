import Submission.P2M.Sol_6f3ed90fa4134f598021ac5390978312
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData

open Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fixedLine_horn_limit_data
    (D : FixedLineHornData) (F : HornForwardData D) :
    ∃ L : HornLimitData D, L.forwardData = F := by
  first
    | (revert D F; exact @_root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution)
    | (revert D F; exact no_implicit_lambda% _root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution)
    | (revert D F; exact _root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution)
    | (apply _root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution <;> assumption)
    | exact _root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution
    | (intros; apply _root_.P2M_Sol_6f3ed90fa4134f598021ac5390978312.solution <;> assumption)
