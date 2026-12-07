import Submission.P2M.Sol_5adbf3c9ff9c4842aa787de71a92a6a3
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fashoda_meet
    {f g : Icc (0 : ℝ) 1 → Fin 2 → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_range : ∀ s, ∀ i, f s i ∈ Icc (0 : ℝ) 1)
    (hg_range : ∀ t, ∀ i, g t i ∈ Icc (0 : ℝ) 1)
    (hf0 : (f ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 0 = 0)
    (hf1 : (f ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 0 = 1)
    (hg0 : (g ⟨0, left_mem_Icc.mpr (by norm_num)⟩) 1 = 0)
    (hg1 : (g ⟨1, right_mem_Icc.mpr (by norm_num)⟩) 1 = 1) :
    ∃ s t : Icc (0 : ℝ) 1, f s = g t := by
  first
    | (revert f g hf_cont hg_cont hf_range hg_range hf0 hf1 hg0 hg1; exact @_root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution)
    | (revert f g hf_cont hg_cont hf_range hg_range hf0 hf1 hg0 hg1; exact no_implicit_lambda% _root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution)
    | (revert f g hf_cont hg_cont hf_range hg_range hf0 hf1 hg0 hg1; exact _root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution)
    | (apply _root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution <;> assumption)
    | exact _root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution
    | (intros; apply _root_.P2M_Sol_5adbf3c9ff9c4842aa787de71a92a6a3.solution <;> assumption)
