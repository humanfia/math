import Submission.P2M.Sol_2525323cfc79434cb39f1e283ce56305
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointFlip_homeomorph_of_invariant {O : Plane} {C : Set Plane}
    (hC : C ⊆ flipDomain O) (hmap : MapsTo (endpointFlip O) C C) :
    ∃ e : C ≃ₜ C, ∀ X : C, (e X : Plane) = endpointFlip O X := by
  first
    | (revert O C hC hmap; exact @_root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution)
    | (revert O C hC hmap; exact no_implicit_lambda% _root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution)
    | (revert O C hC hmap; exact _root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution)
    | (apply _root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution <;> assumption)
    | exact _root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution
    | (intros; apply _root_.P2M_Sol_2525323cfc79434cb39f1e283ce56305.solution <;> assumption)
