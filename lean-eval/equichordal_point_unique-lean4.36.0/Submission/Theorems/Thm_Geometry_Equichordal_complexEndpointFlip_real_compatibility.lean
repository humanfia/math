import Submission.P2M.Sol_e29b741a790e477e8bd1a4c1dd3b3eed
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexEndpointFlip_real_compatibility {O p : Plane} (hp : p ∈ flipDomain O) :
    complexifyPoint p ∈ complexEndpointFlipDomain O ∧
      complexEndpointFlip O (complexifyPoint p) = complexifyPoint (endpointFlip O p) := by
  first
    | (revert O p hp; exact @_root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution)
    | (revert O p hp; exact no_implicit_lambda% _root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution)
    | (revert O p hp; exact _root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution)
    | (apply _root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution <;> assumption)
    | exact _root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution
    | (intros; apply _root_.P2M_Sol_e29b741a790e477e8bd1a4c1dd3b3eed.solution <;> assumption)
