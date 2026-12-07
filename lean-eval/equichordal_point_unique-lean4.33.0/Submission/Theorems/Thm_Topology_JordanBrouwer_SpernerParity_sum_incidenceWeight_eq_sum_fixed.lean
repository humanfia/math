import Submission.P2M.Sol_110d4acc19c045d1b1754c23ce0debc3
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerIncidence

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.SpernerParity.sum_incidenceWeight_eq_sum_fixed {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1)) (pivot : Fin (n + 2)) :
    ∑ a, incidenceWeight label pivot a =
      ∑ a ∈ Finset.univ.filter (fun a : FacetIncidence n N => incidencePartner a = a),
        incidenceWeight label pivot a := by
  first
    | (revert n N label pivot; exact @_root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution)
    | (revert n N label pivot; exact no_implicit_lambda% _root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution)
    | (revert n N label pivot; exact _root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution)
    | (apply _root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution <;> assumption)
    | exact _root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution
    | (intros; apply _root_.P2M_Sol_110d4acc19c045d1b1754c23ce0debc3.solution <;> assumption)
