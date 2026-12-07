import Submission.P2M.Sol_02ee29d421b744e386c47b89dc625344
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Analytic.Constructions

open Geometry.Equichordal Set Topology Filter Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_preconnected_transverse_fan_cover (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (A : Set (DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hA : IsPreconnected A) (hbound : Bornology.IsBounded (T.parameter '' A)) :
    ∃ n : ℕ, ∃ g : (Fin n → Bool) → ℂ → ℂ × ℂ,
      (∀ w, AnalyticOnNhd ℂ (g w) (ball (0 : ℂ) D.r) ∧
        g w 0 = (fanHalfCenter (fanWordIndex 0 (List.ofFn w)), 0) ∧
        ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (g w) (0, v) 0) ∧
      ∀ x ∈ A, ‖T.parameter x‖ < D.r →
        ∃ w, T.phase x = affineToCP2 (g w (T.parameter x)) := by
  first
    | (revert cfg D T A hA hbound; exact @_root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution)
    | (revert cfg D T A hA hbound; exact no_implicit_lambda% _root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution)
    | (revert cfg D T A hA hbound; exact _root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution)
    | (apply _root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution <;> assumption)
    | exact _root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution
    | (intros; apply _root_.P2M_Sol_02ee29d421b744e386c47b89dc625344.solution <;> assumption)
