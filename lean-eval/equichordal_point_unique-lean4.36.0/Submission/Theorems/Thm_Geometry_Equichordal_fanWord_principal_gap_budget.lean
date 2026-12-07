import Submission.P2M.Sol_a09e8857a6844e84b244c276cab9662e
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_principal_gap_budget :
    (∀ w : List Bool, w.count true ≤ 2 * (fanWordActiveTrace w).length + 1 ∧
      (fanWordIndex 0 w = 0 → w.count true ≤ 2 * (fanWordActiveTrace w).length)) ∧
    (∀ u v : List Bool, (fanWordActiveTrace v).length ≤ (fanWordActiveTrace (u ++ v)).length) ∧
    (∀ (u v : List Bool) (N : ℕ), fanWordIndex 0 v ≠ 0 →
      N ≤ (fanWordActiveTrace (u ++ List.replicate N false ++ v)).length) := by
  first
    | (exact @_root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution)
    | (exact _root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution)
    | (apply _root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution <;> assumption)
    | exact _root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution
    | (intros; apply _root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution <;> assumption)
