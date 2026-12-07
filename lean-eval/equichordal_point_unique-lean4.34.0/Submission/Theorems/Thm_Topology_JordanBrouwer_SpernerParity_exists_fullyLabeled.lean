import Submission.P2M.Sol_e435e628b027477ea6cb607570131584
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.SpernerParity.exists_fullyLabeled {d N : ℕ} (hN : 0 < N)
    (label : GridVertex d N → CubeLabel d) (hadm : SpernerAdmissible label) :
    ∃ s : KuhnSimplex d N, FullyLabeled label s := by
  first
    | (revert d N hN label hadm; exact @_root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution)
    | (revert d N hN label hadm; exact no_implicit_lambda% _root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution)
    | (revert d N hN label hadm; exact _root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution)
    | (apply _root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution <;> assumption)
    | exact _root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution
    | (intros; apply _root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution <;> assumption)
