import Submission.P2M.Sol_8a72fa01227e48e59c975888c6c6f23c
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig

open LeanEval.Geometry.Equichordal Metric Set Topology
open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.encoded_pair_to_generalized {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : (interior K).Nonempty)
    (hpair : ∃ P Q, P ≠ Q ∧ IsEquichordalPoint K P ∧
      IsEquichordalPoint K Q) :
    Nonempty GeneralizedConfig := by
  first
    | (revert K hK hconv hne hpair; exact @_root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution)
    | (revert K hK hconv hne hpair; exact no_implicit_lambda% _root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution)
    | (revert K hK hconv hne hpair; exact _root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution)
    | (apply _root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution <;> assumption)
    | exact _root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution
    | (intros; apply _root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution <;> assumption)
