import Submission.P2M.Sol_f61744ffe6b847618e7c76c2563dead3
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap

open LeanEval.Geometry.Equichordal Geometry.Equichordal Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centeredEndpointMap_homeomorph_of_invariant {O : Plane} {C : Set Plane}
    (hC : C ⊆ flipDomain O) (hflip : MapsTo (endpointFlip O) C C)
    (hneg : MapsTo (fun X : Plane => -X) C C) :
    ∃ U : C ≃ₜ C,
      (∀ p : C, (U p : Plane) = centeredEndpointMap O p) ∧
      (∀ p : C, (U.symm p : Plane) = endpointFlip O (-(p : Plane))) ∧
      (∀ p : C, (U (U p) : Plane) = endpointFlip (-O) (endpointFlip O p)) := by
  first
    | (revert O C hC hflip hneg; exact @_root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution)
    | (revert O C hC hflip hneg; exact no_implicit_lambda% _root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution)
    | (revert O C hC hflip hneg; exact _root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution)
    | (apply _root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution <;> assumption)
    | exact _root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution
    | (intros; apply _root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution <;> assumption)
