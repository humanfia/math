import Submission.P2M.Sol_00f0e5a6185041e98465d72c058712cd
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryHistoryModel
import Submission.Definitions.Def_Geometry_Equichordal_FiniteBoundaryHistoryModels
import Mathlib.Data.Set.Countable

open Geometry.Equichordal Set Filter Topology Metric Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnchoredHistory_countable_full_ordinary_model (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (A : BoundaryHistoryModel cfg D n) (E : Set (ball (0 : ℂ) D.r)),
      E.Countable ∧ (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ∉ E ∧
      ∀ H : BoundaryAnchoredHistory D n, anchoredHistoryParameter H ∉ E →
        (∃ x : A.Carrier, A.history x = H) ∧ H.IsOrdinary := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution)
    | (apply _root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution <;> assumption)
    | exact _root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution
    | (intros; apply _root_.P2M_Sol_00f0e5a6185041e98465d72c058712cd.solution <;> assumption)
