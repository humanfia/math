/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/TimeDepth.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/TimeDepth.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.NestedTime
import Submission.Obl.br3_variable_shape_cap_standardization.ShapeBins

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Obl.br3_variable_shape_cap_standardization

/-- The exact rho-depth of a binary cell, used for finite normalization.
At fixed real requested depth its rounding error tends to zero. -/
noncomputable def dyadicTimeDepth (ρ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log 2 / Real.log (1 / ρ)

theorem dyadicTimeDepth_width {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ρ ^ dyadicTimeDepth ρ n = dyadicTimeWidth n := by
  have hl : Real.log ρ ≠ 0 := (Real.log_neg hρ hρ1).ne
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos hρ _) (dyadicTimeWidth_pos n)
  rw [Real.log_rpow hρ]
  simp only [dyadicTimeDepth, dyadicTimeWidth, one_div, Real.log_inv, Real.log_pow]
  field_simp

/-- Binary depths are exactly the already available downward depth rounding. -/
theorem dyadicTimeDepth_level {ρ u : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    dyadicTimeDepth ρ (dyadicTimeLevel ρ u) =
      roundedDepth (Real.log 2 / Real.log (1 / ρ)) u := by
  have hp : Real.log (1 / ρ) ≠ 0 :=
    (Real.log_pos ((one_lt_div hρ).mpr hρ1)).ne'
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have heq : Real.log (1 / ρ) * u / Real.log 2 =
      u / (Real.log 2 / Real.log (1 / ρ)) := by field_simp
  unfold dyadicTimeDepth dyadicTimeLevel roundedDepth
  rw [heq]
  ring

theorem dyadicTimeDepth_level_bounds {ρ u : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hu : 0 ≤ u) :
    0 ≤ dyadicTimeDepth ρ (dyadicTimeLevel ρ u) ∧
      dyadicTimeDepth ρ (dyadicTimeLevel ρ u) ≤ u ∧
      u < dyadicTimeDepth ρ (dyadicTimeLevel ρ u) +
        Real.log 2 / Real.log (1 / ρ) := by
  rw [dyadicTimeDepth_level hρ hρ1]
  exact roundedDepth_bounds (div_pos (Real.log_pos (by norm_num))
    (Real.log_pos ((one_lt_div hρ).mpr hρ1))) hu

/-- The conditional precision is exact after using the binary cell's
actual rho-depth. There is no multiplicative width error in this identity. -/
theorem dyadicTime_local_precision {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (n : ℕ) (t : ℝ) :
    ρ ^ t / dyadicTimeWidth n = ρ ^ (t - dyadicTimeDepth ρ n) := by
  rw [Real.rpow_sub hρ, dyadicTimeDepth_width hρ hρ1]

end Submission.Obl.br3_selected_profile_affine_block_laws
