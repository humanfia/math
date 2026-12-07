import Submission.P2M.Sol_069ca190523144c683922b5261ba1afb
import Submission.Definitions.Def_Geometry_Equichordal_AnchoredProjectiveHistories

open Geometry.Equichordal Topology Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.anchored_projective_history_proper_projections {B : Type*} [TopologicalSpace B] [T2Space B]
    (b : ℂ) (φ : B → CP2) (hφ : Continuous φ) (n : ℕ) :
    IsProperMap (@anchoredHistoryParameter B b φ n) ∧
    Function.Surjective (@anchoredHistoryParameter B b φ n) ∧
    IsProperMap (@anchoredHistoryDrop B b φ n) ∧
    Function.Surjective (@anchoredHistoryDrop B b φ n) := by
  first
    | (revert B b φ hφ n; exact @_root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution)
    | (revert B b φ hφ n; exact no_implicit_lambda% _root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution)
    | (revert B b φ hφ n; exact _root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution)
    | (apply _root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution <;> assumption)
    | exact _root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution
    | (intros; apply _root_.P2M_Sol_069ca190523144c683922b5261ba1afb.solution <;> assumption)
