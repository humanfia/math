import Submission.P2M.Sol_511f70bf4adc4eebac885fbccb0f748c
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnchoredHistories

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_zero_parameter_axial_phases (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (n : ℕ) (H : BoundaryAnchoredHistory D n)
    (hH : (anchoredHistoryParameter H).val = 0) :
    ∀ i : Fin (n + 1), ∃ k : ℤ,
      anchoredHistoryPhase H i = affineToCP2 (fanHalfCenter k, 0) ∧
      1 / 2 - cfg.b ≤ ‖fanHalfCenter k - (cfg.b : ℂ)‖ ∧
      1 / 2 - cfg.b ≤ ‖fanHalfCenter k + (cfg.b : ℂ)‖ := by
  first
    | (revert cfg D n H hH; exact @_root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution)
    | (revert cfg D n H hH; exact no_implicit_lambda% _root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution)
    | (revert cfg D n H hH; exact _root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution)
    | (apply _root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution <;> assumption)
    | exact _root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution
    | (intros; apply _root_.P2M_Sol_511f70bf4adc4eebac885fbccb0f748c.solution <;> assumption)
