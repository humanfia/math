import Submission.P2M.Sol_7de3130ae66c4cc0a2508a96b6b61511
import ChallengeDeps

open LeanEval.Geometry.Equichordal
open Metric Set


set_option maxHeartbeats 1000000 in
theorem _root_.Submission.equichordal_point_unique {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty) :
    ¬ ∃ P Q : Plane,
      P ≠ Q ∧ IsEquichordalPoint K P ∧ IsEquichordalPoint K Q := by
  first
    | (revert K hK hconv hne; exact @_root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution)
    | (revert K hK hconv hne; exact no_implicit_lambda% _root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution)
    | (revert K hK hconv hne; exact _root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution)
    | (apply _root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution <;> assumption)
    | exact _root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution
    | (intros; apply _root_.P2M_Sol_7de3130ae66c4cc0a2508a96b6b61511.solution <;> assumption)
