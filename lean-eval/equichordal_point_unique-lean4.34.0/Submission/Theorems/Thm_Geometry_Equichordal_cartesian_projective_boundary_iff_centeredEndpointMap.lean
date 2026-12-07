import Submission.P2M.Sol_219810969d034829be278f1d1df6145d
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_boundary_iff_centeredEndpointMap (cfg : GeneralizedConfig) (p q : Plane)
    (hp : p ∈ frontier cfg.K) (hq : q ∈ frontier cfg.K) :
    CartesianProjectiveRelation (cfg.b : ℂ)
      (affineToCP2 (complexifyPoint p)) (affineToCP2 (complexifyPoint q)) ↔
        q = centeredEndpointMap (axisPoint cfg.b) p := by
  first
    | (revert cfg p q hp hq; exact @_root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution)
    | (revert cfg p q hp hq; exact no_implicit_lambda% _root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution)
    | (revert cfg p q hp hq; exact _root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution)
    | (apply _root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution <;> assumption)
    | exact _root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution
    | (intros; apply _root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution <;> assumption)
