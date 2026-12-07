import Submission.P2M.Sol_0dcc3f09970248648b9517b14c2f2d4e
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.SpernerParity.sum_det_augmentedMatrix_eq_one {d N : ℕ} (hN : 0 < N)
    (label : GridVertex d N → CubeLabel d) (hadm : SpernerAdmissible label) :
    ∑ s : KuhnSimplex d N, (augmentedMatrix label s).det = 1 := by
  first
    | (revert d N hN label hadm; exact @_root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution)
    | (revert d N hN label hadm; exact no_implicit_lambda% _root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution)
    | (revert d N hN label hadm; exact _root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution)
    | (apply _root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution <;> assumption)
    | exact _root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution
    | (intros; apply _root_.P2M_Sol_0dcc3f09970248648b9517b14c2f2d4e.solution <;> assumption)
