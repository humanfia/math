import Mathlib

open Function Metric
open scoped NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

variable {E : Type*} [NormedAddCommGroup E]

/-- A perturbation of the identity with Lipschitz displacement at most
one half has a 2-Lipschitz inverse. The inverse displacement costs at most
twice the Lipschitz constant of the forward displacement. -/
theorem inverse_lipschitz_displacement (H : E ≃ₜ E) {ε : ℝ≥0} (half : ε ≤ 1/2)
    (lip : LipschitzWith ε (fun x => H x-x)) :
    LipschitzWith 2 H.symm ∧ LipschitzWith (2*ε) (fun x => H.symm x-x) := by
  let w (x : E) := H x - x
  have half' : (ε:ℝ) ≤ 1/2 := by exact_mod_cast half
  have inverse : LipschitzWith 2 H.symm := LipschitzWith.of_dist_le_mul fun x y => by
    let u := H.symm x
    let v := H.symm y
    have eq : u-v = (x-y) - (w u-w v) := by simp [u,v,w]; abel
    have bound := norm_sub_le (x-y) (w u-w v)
    rw [←eq] at bound
    have small : ‖w u-w v‖ ≤ (ε:ℝ)*‖u-v‖ := by
      simpa only [dist_eq_norm,w] using lip.dist_le_mul u v
    simp only [dist_eq_norm,NNReal.coe_ofNat]
    change ‖u-v‖ ≤ (2:ℝ)*‖x-y‖
    linarith [mul_le_mul_of_nonneg_right half' (norm_nonneg (u-v))]
  refine ⟨inverse,?_⟩
  have eq : (fun x => H.symm x-x) = fun x => -(w (H.symm x)) := by
    funext x
    simp [w]
  rw [eq,mul_comm]
  exact (lip.comp inverse).neg

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
