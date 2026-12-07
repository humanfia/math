import Submission.P2M.Sol_8bcd063bb5db429998936714a4016df2
import Submission.Definitions.Def_Geometry_Equichordal_FixedLineData

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fixedLine_reflection_shrink_to_hornData_controlled
    (D : FixedLineAnalyticInput) :
    ∃ H : FixedLineHornData,
      H.T = D.T ∧ H.inner = D.inner ∧ H.q = D.q ∧
        H.tube ⊆ D.tube := by
  first
    | (revert D; exact @_root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution)
    | (revert D; exact no_implicit_lambda% _root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution)
    | (revert D; exact _root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution)
    | (apply _root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution <;> assumption)
    | exact _root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution
    | (intros; apply _root_.P2M_Sol_8bcd063bb5db429998936714a4016df2.solution <;> assumption)
