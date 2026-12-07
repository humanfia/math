import Submission.P2M.Sol_91e484af472b4815bce96f4971d40add
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.SpernerParity.det_augmentedMatrix {d N : ℕ} (label : GridVertex d N → CubeLabel d)
    (s : KuhnSimplex d N) :
    (augmentedMatrix label s).det = if FullyLabeled label s then 1 else 0 := by
  first
    | (revert d N label s; exact @_root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution)
    | (revert d N label s; exact no_implicit_lambda% _root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution)
    | (revert d N label s; exact _root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution)
    | (apply _root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution <;> assumption)
    | exact _root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution
    | (intros; apply _root_.P2M_Sol_91e484af472b4815bce96f4971d40add.solution <;> assumption)
