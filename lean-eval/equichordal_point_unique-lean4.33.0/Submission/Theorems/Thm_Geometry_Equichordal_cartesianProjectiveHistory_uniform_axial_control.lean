import Submission.P2M.Sol_8bd25fe022b348a0addc8562eb021e28
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Analysis.Normed.Group.Continuity

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesianProjectiveHistory_uniform_axial_control (b : ℂ) (d : ℝ) (hd : 0 < d)
    (hgap : ∀ k : ℤ, d ≤ ‖fanHalfCenter k - b‖ ∧ d ≤ ‖fanHalfCenter k + b‖)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : CartesianProjectiveHistory b N) (k : ℤ) (q : ℂ × ℂ),
      (H.val 0 = affineToCP2 q ∨ H.val (Fin.last N) = affineToCP2 q) →
      ‖q - (fanHalfCenter k, 0)‖ < δ →
      ∀ i : Fin (N + 1), ∃ (j : ℤ) (v : ℂ × ℂ),
        H.val i = affineToCP2 v ∧ Even (j - k) ∧ ‖v - (fanHalfCenter j, 0)‖ < ε := by
  first
    | (revert b d hd hgap N ε hε; exact @_root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution)
    | (revert b d hd hgap N ε hε; exact no_implicit_lambda% _root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution)
    | (revert b d hd hgap N ε hε; exact _root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution)
    | (apply _root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution <;> assumption)
    | exact _root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution
    | (intros; apply _root_.P2M_Sol_8bd25fe022b348a0addc8562eb021e28.solution <;> assumption)
