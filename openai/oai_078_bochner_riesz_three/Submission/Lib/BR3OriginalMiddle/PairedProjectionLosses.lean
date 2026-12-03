/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/PairedProjectionLosses.lean,
branch x0145, written after eba1ea21. Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.PairedFrameProjection

namespace Submission.Lib.BR3OriginalMiddle

noncomputable def pairedProjectionFixedCost : ℝ := 548800 * 56 * 153664 * 2 * 4 * 2 * 64

noncomputable def pairedProjectionCapCost (B α x z : ℝ) : ℝ :=
  pairedCoreProductConstant (fun _ => B) (fun _ => B) 1 * 56 *
    (pairedCoreProductConstant (fun _ => B) (fun _ => B) 0 * (2 * B * B) * (4 / α) ^ x) *
    (2 * B * B) * (8 : ℝ) ^ (x + z)

/-- All finite paired-frame costs are polynomial in the ORIGINAL
loss and inverse pin separation. No precision-dependent alphabet
cardinality appears in this bound. -/
theorem paired_projection_cap_cost_le {B α x z : ℝ}
    (hB : 0 < B) (hcost : pairedProjectionFixedCost ≤ B)
    (hα : 0 < α) (hα1 : α ≤ 1) (hsep : B⁻¹ ≤ α)
    (hx1 : x ≤ 1) (hxz2 : x + z ≤ 2) :
    pairedProjectionCapCost B α x z ≤ B ^ 10 := by
  have hinv : 1 / α ≤ B := by
    apply (div_le_iff₀ hα).mpr
    exact (inv_le_iff_one_le_mul₀' hB).mp hsep
  have hbase : 1 ≤ 4 / α := (le_div_iff₀ hα).mpr (by linarith only [hα1])
  have hpow : (4 / α) ^ x ≤ 4 * B := by
    calc
      _ ≤ 4 / α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hx1
      _ = 4 * (1 / α) := by ring
      _ ≤ 4 * B := mul_le_mul_of_nonneg_left hinv (by norm_num)
  have h8 : (8 : ℝ) ^ (x + z) ≤ 64 := by
    calc
      _ ≤ (8 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hxz2
      _ = _ := by norm_num
  have h0 : pairedCoreProductConstant (fun _ => B) (fun _ => B) 0 = 153664 * B ^ 2 := by
    norm_num [pairedCoreProductConstant]
    ring
  have h1 : pairedCoreProductConstant (fun _ => B) (fun _ => B) 1 = 548800 * B ^ 2 := by
    norm_num [pairedCoreProductConstant]
    ring
  unfold pairedProjectionCapCost
  rw [h0, h1]
  calc
    _ ≤ (548800 * B ^ 2) * 56 * ((153664 * B ^ 2) * (2 * B * B) * (4 * B)) *
        (2 * B * B) * 64 := by gcongr
    _ = pairedProjectionFixedCost * B ^ 9 := by unfold pairedProjectionFixedCost; ring
    _ ≤ B * B ^ 9 := mul_le_mul_of_nonneg_right hcost (pow_nonneg hB.le _)
    _ = _ := by ring

end Submission.Lib.BR3OriginalMiddle
