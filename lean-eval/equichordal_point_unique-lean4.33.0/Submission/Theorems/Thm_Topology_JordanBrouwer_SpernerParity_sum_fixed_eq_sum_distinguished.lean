import Submission.P2M.Sol_2ac97f68fba74f41a70166b19cf19166
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerIncidence

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.SpernerParity.sum_fixed_eq_sum_distinguished {n N : ℕ}
    (label : GridVertex (n + 1) N → CubeLabel (n + 1))
    (hadm : SpernerAdmissible label) :
    ∑ a ∈ Finset.univ.filter (fun a : FacetIncidence n N => incidencePartner a = a),
        incidenceWeight label (inductionPivot n) a =
      ∑ a ∈ Finset.univ.filter (fun a : FacetIncidence n N => distinguishedIncidence a),
        incidenceWeight label (inductionPivot n) a := by
  first
    | (revert n N label hadm; exact @_root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution)
    | (revert n N label hadm; exact no_implicit_lambda% _root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution)
    | (revert n N label hadm; exact _root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution)
    | (apply _root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution <;> assumption)
    | exact _root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution
    | (intros; apply _root_.P2M_Sol_2ac97f68fba74f41a70166b19cf19166.solution <;> assumption)
