import Submission.P2M.Sol_53c6301ed7c24d8e9defaf4a6479990c
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels

open Geometry.Equichordal Set Metric Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_phase_nonconstant_of_dense_ordinary (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    {X : Type*} [TopologicalSpace X]
    (H : X → BoundaryAnchoredHistory D n) (hH : Continuous H)
    (hordinary : Dense {x : X | (H x).IsOrdinary})
    (hparameter : ∀ x : X, ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryParameter (H y) = anchoredHistoryParameter (H x)) :
    ∀ (i : Fin (n + 1)) (x : X), ¬ ∀ᶠ y in 𝓝 x,
      anchoredHistoryPhase (H y) i = anchoredHistoryPhase (H x) i := by
  first
    | (revert cfg D n X H hH hordinary hparameter; exact @_root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution)
    | (revert cfg D n X H hH hordinary hparameter; exact no_implicit_lambda% _root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution)
    | (revert cfg D n X H hH hordinary hparameter; exact _root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution)
    | (apply _root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution <;> assumption)
    | exact _root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution
    | (intros; apply _root_.P2M_Sol_53c6301ed7c24d8e9defaf4a6479990c.solution <;> assumption)
