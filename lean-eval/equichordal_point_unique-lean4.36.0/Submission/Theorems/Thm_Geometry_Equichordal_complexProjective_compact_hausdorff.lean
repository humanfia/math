import Submission.P2M.Sol_9f11fbe022084b9caad12857a795e513
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective

open Geometry.Equichordal Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexProjective_compact_hausdorff (n : ℕ) :
    CompactSpace (CP n) ∧ T2Space (CP n) ∧ SecondCountableTopology (CP n) ∧
    IsOpenQuotientMap (Quotient.mk (unitComplexOrbitRel n)) := by
  first
    | (revert n; exact @_root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution)
    | (revert n; exact no_implicit_lambda% _root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution)
    | (revert n; exact _root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution)
    | (apply _root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution <;> assumption)
    | exact _root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution
    | (intros; apply _root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution <;> assumption)
