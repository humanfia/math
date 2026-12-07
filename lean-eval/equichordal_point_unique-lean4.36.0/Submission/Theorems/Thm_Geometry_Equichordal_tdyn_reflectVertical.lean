import Submission.P2M.Sol_0eba37255b3449e68064633e485385f3
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.tdyn_reflectVertical (b : ℝ) (X : Plane) :
    tdynFormula b (reflectVertical X) = reflectVertical (tdynFormula (-b) X) ∧
    (reflectVertical X ∈ dynDomain b ↔ X ∈ dynDomain (-b)) := by
  first
    | (revert b X; exact @_root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution)
    | (revert b X; exact no_implicit_lambda% _root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution)
    | (revert b X; exact _root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution)
    | (apply _root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution <;> assumption)
    | exact _root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution
    | (intros; apply _root_.P2M_Sol_0eba37255b3449e68064633e485385f3.solution <;> assumption)
