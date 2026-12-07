import Submission.P2M.Sol_4c7c457f85d74b188551efc3cffe0e70
import Submission.Definitions.Def_Topology_JordanBrouwer_CubeFixedPointData

open Set Topology.JordanBrouwer
set_option maxHeartbeats 1000000 in
theorem Topology.JordanBrouwer.fixedPointLabel_spec {d N : ℕ} (hN : 0 < N)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hg_maps : MapsTo g (unitCube d) (unitCube d)) :
    SpernerAdmissible (fixedPointLabel hN g) ∧
      (∀ v : GridVertex d N, fixedPointLabel hN g v = none →
        ∀ i : Fin d, v.point hN i - g (v.point hN) i ≤ 0) ∧
      (∀ (v : GridVertex d N) (i : Fin d), fixedPointLabel hN g v = some i →
        0 ≤ v.point hN i - g (v.point hN) i) := by
  first
    | (revert d N hN g hg_maps; exact @_root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution)
    | (revert d N hN g hg_maps; exact no_implicit_lambda% _root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution)
    | (revert d N hN g hg_maps; exact _root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution)
    | (apply _root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution <;> assumption)
    | exact _root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution
    | (intros; apply _root_.P2M_Sol_4c7c457f85d74b188551efc3cffe0e70.solution <;> assumption)
