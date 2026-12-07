import Submission.P2M.Context_af731a1ae78f47c2adbb8f00687b5d21
import Submission.Theorems.Thm_Topology_JordanBrouwer_SpernerParity_det_augmentedMatrix
import Submission.Theorems.Thm_Topology_JordanBrouwer_SpernerParity_sum_det_augmentedMatrix_eq_one
                                                                            
                                                                                       

open Topology.JordanBrouwer Topology.JordanBrouwer.SpernerParity

theorem _root_.P2M_Sol_e435e628b027477ea6cb607570131584.solution {d N : ℕ} (hN : 0 < N)
    (label : GridVertex d N → CubeLabel d) (hadm : SpernerAdmissible label) :
    ∃ s : KuhnSimplex d N, FullyLabeled label s := by
  by_contra h
  push Not at h
  have hzero : ∑ s : KuhnSimplex d N, (augmentedMatrix label s).det = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    simp [det_augmentedMatrix, h s]
  rw [sum_det_augmentedMatrix_eq_one hN label hadm] at hzero
  exact one_ne_zero hzero

