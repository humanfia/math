import Submission.P2M.Sol_8730e2536b1441f5bbe29a231dfb4407
import Submission.Definitions.Def_Topology_JordanBrouwer_SpernerGrid

open Set Topology.JordanBrouwer
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.KuhnSimplex.vertex_point_dist_sq_le_div {d N : ℕ} (hN : 0 < N)
    (s : KuhnSimplex d N) (k l : Fin (d + 1)) :
    dist ((s.vertex k).point hN) ((s.vertex l).point hN) ^ 2 ≤ (d : ℝ) / N := by
  first
    | (revert d N hN s k l; exact @_root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution)
    | (revert d N hN s k l; exact no_implicit_lambda% _root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution)
    | (revert d N hN s k l; exact _root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution)
    | (apply _root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution <;> assumption)
    | exact _root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution
    | (intros; apply _root_.P2M_Sol_8730e2536b1441f5bbe29a231dfb4407.solution <;> assumption)
