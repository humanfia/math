import Submission.P2M.Context_86d3cc4d0ba0484b96456773ab01233a
import Submission.Theorems.Thm_Geometry_Equichordal_fanSlopeTransfer_perturbation_bound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
                                                                            
                                            
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_8665859961124527ba9b9ddf3a788f5b.solution (b c x : ℂ) (d E t : ℝ) (hd : 0 < d)
    (hE : 0 ≤ E) (hcm : d ≤ ‖c - b‖) (hcp : d ≤ ‖c + b‖)
    (hsmall : E * t ^ 2 ≤ d / 2) (hxc : ‖x - c‖ ≤ E * t ^ 2) :
    x + b ≠ 0 ∧ ‖fanSlopeTransfer b x‖ ≤
      ‖fanSlopeTransfer b c‖ * Real.exp (4 * E / d * t ^ 2) := by
  let ε := E * t ^ 2 / d
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hε2 : ε ≤ 1 / 2 := (div_le_iff₀ hd).2 (by linarith)
  have hε1 : ε < 1 := by linarith
  have heq : ε * d = E * t ^ 2 := by dsimp [ε]; field_simp
  obtain ⟨hne, hbound⟩ := fanSlopeTransfer_perturbation_bound b c x d ε hd
    hcm hcp hε hε1 (by rwa [heq])
  refine ⟨hne, hbound.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
  calc
    (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - ε)).2
      nlinarith [mul_nonneg hε (show 0 ≤ 1 / 2 - ε by linarith)]
    _ ≤ Real.exp (4 * ε) := by simpa [add_comm] using Real.add_one_le_exp (4 * ε)
    _ = Real.exp (4 * E / d * t ^ 2) := by congr 1; dsimp [ε]; ring

