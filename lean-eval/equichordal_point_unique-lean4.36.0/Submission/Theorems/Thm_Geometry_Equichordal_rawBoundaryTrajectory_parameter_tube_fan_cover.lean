import Submission.P2M.Sol_251cdd8318034173b58e891187a57f90
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_parameter_tube_fan_cover (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (x : DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hx : ‖T.parameter x‖ < D.r) :
    ∃ w : List Bool,
      T.phase x = affineToCP2 (semiProjectivePoint (cfg.b : ℂ)
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w (T.parameter x)).1
        (fanWordCurve (cfg.b : ℂ) D.B.μ (boundaryFanSeed D.B) w (T.parameter x)).2) := by
  first
    | (revert cfg D T x hx; exact @_root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution)
    | (revert cfg D T x hx; exact no_implicit_lambda% _root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution)
    | (revert cfg D T x hx; exact _root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution)
    | (apply _root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution <;> assumption)
    | exact _root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution
    | (intros; apply _root_.P2M_Sol_251cdd8318034173b58e891187a57f90.solution <;> assumption)
