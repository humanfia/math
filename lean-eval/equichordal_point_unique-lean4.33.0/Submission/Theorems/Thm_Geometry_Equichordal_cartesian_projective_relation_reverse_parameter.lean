import Submission.P2M.Sol_741c4f1fa623416d849e71fe6292922f
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_relation_reverse_parameter (b : ℂ) (p q : CP2) :
    CartesianProjectiveRelation b p q ↔ CartesianProjectiveRelation (-b) q p := by
  first
    | (revert b p q; exact @_root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution)
    | (revert b p q; exact no_implicit_lambda% _root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution)
    | (revert b p q; exact _root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution)
    | (apply _root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution <;> assumption)
    | exact _root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution
    | (intros; apply _root_.P2M_Sol_741c4f1fa623416d849e71fe6292922f.solution <;> assumption)
