import Submission.P2M.Sol_143adb40a78646efbf69edc6ff34e733
import Submission.Definitions.Def_Geometry_Equichordal_RealBoundaryTrajectories

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set Topology Filter Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_real_locus_homeomorph (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    IsClosed T.realLocus ∧
      ∃ e : ℝ ≃ₜ T.realLocus, ∃ S : ℝ → frontier cfg.K,
        IsOpenEmbedding S ∧
        AnalyticOnNhd ℝ (fun t => (S t : Plane)) univ ∧
        range S = {p : frontier cfg.K | (p : Plane) ≠ axisPoint (1 / 2)} ∧
        (S 0 : Plane) = axisPoint (-1 / 2) ∧
        (∀ t : ℝ, T.parameter (e t).val = (t : ℂ)) ∧
        (∀ x : T.realLocus, e.symm x = (T.parameter x.val).re) ∧
        (∀ t : ℝ, T.phase (e t).val = affineToCP2 (complexifyPoint (S t))) ∧
        (∀ t : ℝ, T.shift (e t).val = (e (D.B.μ * t)).val) ∧
        InjOn T.phase T.realLocus := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution)
    | (apply _root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution <;> assumption)
    | exact _root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution
    | (intros; apply _root_.P2M_Sol_143adb40a78646efbf69edc6ff34e733.solution <;> assumption)
