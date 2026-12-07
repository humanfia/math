import Submission.P2M.Sol_f1978eadd8b945728500dfbcc623ea5e
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnalyticCharts

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryAnalyticCharts_of_attracting_dynamics {C : Set Plane}
    (T : C ≃ₜ C) (f g : Plane → Plane)
    (hf : ∀ q : C, (T q : Plane) = f q)
    (hg : ∀ q : C, (T.symm q : Plane) = g q)
    (hfAnalytic : AnalyticOnNhd ℝ f C)
    (hgAnalytic : AnalyticOnNhd ℝ g C)
    (a b : C) (A B : BoundaryAnalyticChart C)
    (ha : A.center = a) (hb : B.center = b)
    (hlimit : ∀ q : C, q ≠ b →
      Tendsto (fun n : ℕ ↦ (T^[n]) q) atTop (𝓝 a)) :
    ∀ q : C, ∃ D : BoundaryAnalyticChart C, D.center = q := by
  first
    | (revert C T f g hf hg hfAnalytic hgAnalytic a b A B ha hb hlimit; exact @_root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution)
    | (revert C T f g hf hg hfAnalytic hgAnalytic a b A B ha hb hlimit; exact no_implicit_lambda% _root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution)
    | (revert C T f g hf hg hfAnalytic hgAnalytic a b A B ha hb hlimit; exact _root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution)
    | (apply _root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution <;> assumption)
    | exact _root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution
    | (intros; apply _root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution <;> assumption)
