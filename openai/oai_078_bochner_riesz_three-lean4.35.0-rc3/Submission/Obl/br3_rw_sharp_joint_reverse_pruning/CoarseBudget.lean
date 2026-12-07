/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/CoarseBudget.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib

/-! The scalar input-loss budget for a coarse mesh. -/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

theorem coarse_power_tolerance {ρ h ζ η ηc K : ℝ}
    (hρ : 0 < ρ) (hh : 0 < h) (hηc : 0 ≤ ηc) (hhζ : h ≤ ρ ^ ζ)
    (hbudget : (K * (3 : ℝ) ^ ηc) * ρ ^ (ζ * ηc - η) ≤ 1) :
    K * ρ ^ (-η) ≤ (3 * h) ^ (-ηc) := by
  have hprod : (K * ρ ^ (-η)) * (3 * ρ ^ ζ) ^ ηc ≤ 1 := by
    have heq : (K * ρ ^ (-η)) * (3 * ρ ^ ζ) ^ ηc =
        (K * (3 : ℝ) ^ ηc) * ρ ^ (ζ * ηc - η) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ.le _),
        ← Real.rpow_mul hρ.le]
      calc
        _ = (K * (3 : ℝ) ^ ηc) * (ρ ^ (-η) * ρ ^ (ζ * ηc)) := by ring
        _ = _ := by rw [← Real.rpow_add hρ]; congr 2; ring
    rw [heq]
    exact hbudget
  have hinv : K * ρ ^ (-η) ≤ (3 * ρ ^ ζ) ^ (-ηc) := by
    rw [Real.rpow_neg (by positivity : 0 ≤ 3 * ρ ^ ζ), ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr (by simpa using hprod)
  exact hinv.trans (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 3 * h)
    (by linarith : 3 * h ≤ 3 * ρ ^ ζ) (by linarith : -ηc ≤ 0))

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
