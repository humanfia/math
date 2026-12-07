import Mathlib

namespace Submission.Obl.br3_regular_time_mesh_transfer

lemma exists_rpow_threshold {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ρ ^ d ≤ e := by
  refine ⟨e ^ (1 / d), Real.rpow_pos_of_pos he _, fun ρ hρ hρ₀ => ?_⟩
  calc
    ρ ^ d ≤ (e ^ (1 / d)) ^ d := Real.rpow_le_rpow hρ.le hρ₀.le hd.le
    _ = e := by rw [← Real.rpow_mul he.le, one_div_mul_cancel hd.ne', Real.rpow_one]

end Submission.Obl.br3_regular_time_mesh_transfer
