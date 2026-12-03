import Mathlib

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning
namespace Pruning

theorem doubling_tolerance {ρ a b C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : a ≤ b / 2) (hC : 0 ≤ C)
    (hsmall : C * (2 : ℝ) ^ b * ρ ^ (b / 2) ≤ 1) :
    C * ρ ^ (-a) ≤ (2 * ρ) ^ (-b) := by
  rw [Real.rpow_neg (by positivity : 0 ≤ 2 * ρ), Real.mul_rpow (by norm_num) hρ.le]
  rw [← one_div]
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ b * ρ ^ b)).mpr
  calc
    (C * ρ ^ (-a)) * ((2 : ℝ) ^ b * ρ ^ b) =
        C * (2 : ℝ) ^ b * ρ ^ (b - a) := by
      rw [Real.rpow_sub hρ]
      rw [Real.rpow_neg hρ.le]
      ring
    _ ≤ C * (2 : ℝ) ^ b * ρ ^ (b / 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by positivity)
    _ ≤ 1 := hsmall

/-- A bound at twice the precision implies the requested original-scale
bound, including the radii between the original and doubled cutoffs. -/
theorem reverse_scaling {ρ r R d t e eps : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hRr : R ≤ 2 * r) (hR : 0 ≤ R)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (he : 0 ≤ e)
    (hsmall : (2 : ℝ) ^ d * ρ ^ (eps - e) ≤ 1) :
    (2 * ρ) ^ (-e) * R ^ (d - t) * (2 * ρ) ^ t ≤
      ρ ^ (-eps) * r ^ (d - t) * ρ ^ t := by
  have hr : 0 < r := hρ.trans_le hρr
  have hpower : (2 * ρ) ^ (-e) ≤ ρ ^ (-e) :=
    Real.rpow_le_rpow_of_nonpos hρ (by linarith) (by linarith)
  have hRpower : R ^ (d - t) ≤ (2 : ℝ) ^ (d - t) * r ^ (d - t) := by
    calc
      _ ≤ (2 * r) ^ (d - t) := Real.rpow_le_rpow hR hRr hσ
      _ = _ := Real.mul_rpow (by norm_num) hr.le
  have hcoef : (2 : ℝ) ^ d * ρ ^ (-e) ≤ ρ ^ (-eps) := by
    calc
      _ = ((2 : ℝ) ^ d * ρ ^ (eps - e)) * ρ ^ (-eps) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ 1 * ρ ^ (-eps) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  calc
    _ ≤ ρ ^ (-e) * ((2 : ℝ) ^ (d - t) * r ^ (d - t)) * (2 * ρ) ^ t := by
      gcongr
    _ = ((2 : ℝ) ^ d * ρ ^ (-e)) * r ^ (d - t) * ρ ^ t := by
      rw [Real.mul_rpow (by norm_num) hρ.le]
      have hp : (2 : ℝ) ^ (d - t) * (2 : ℝ) ^ t = (2 : ℝ) ^ d := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc
        _ = ((2 : ℝ) ^ (d - t) * (2 : ℝ) ^ t) * ρ ^ (-e) * r ^ (d - t) * ρ ^ t := by ring
        _ = _ := by rw [hp]
    _ ≤ _ := by gcongr

end Pruning
end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
