/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CellGainScalar.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CellUnionCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

/-- The complementary scale powers cancel using the actual point-cell
multiplicity bound. The remaining strict gain pays the fixed local-model
constant and both source losses. -/
theorem cell_gain_scalar {ρ R w d t e g η v ζ M B U : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hR : 0 < R) (hw : 0 < w)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hM : 0 ≤ M)
    (hRρ : R ≤ ρ ^ ζ) (hproduct : w * R ≤ ρ)
    (hloss : g + η + v ≤ ζ * e / 2)
    (hcost : (3136 * (2 : ℝ) ^ d) * ρ ^ (ζ * e / 2) ≤ 1)
    (hparent : 1 ≤ ρ ^ (-η) * (2 * w) ^ d * B)
    (hsum : ((1 / 3136 : ℝ) * R ^ (-(t + e)) * M) * B ≤
      (ρ ^ (-v) * w ^ (-(d - t))) * U) :
    ρ ^ (-(t + g)) * M ≤ U := by
  let A := ρ ^ (-η) * (2 * w) ^ d
  let K := ρ ^ (-v) * w ^ (-(d - t))
  let H := (1 / 3136 : ℝ) * R ^ (-(t + e)) * M
  let E := ρ ^ (-(t + g)) * M
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHK : H ≤ A * K * U := by
    calc
      H ≤ H * (A * B) := le_mul_of_one_le_right hH hparent
      _ = A * (H * B) := by ring
      _ ≤ A * (K * U) := mul_le_mul_of_nonneg_left hsum hA.le
      _ = _ := by ring
  have hzoom : R ^ e ≤ ρ ^ (ζ * e) := by
    calc
      _ ≤ (ρ ^ ζ) ^ e := Real.rpow_le_rpow hR.le hRρ he
      _ = _ := (Real.rpow_mul hρ.le _ _).symm
  have hreserve : (3136 * (2 : ℝ) ^ d) * ρ ^ (-(g + η + v)) * R ^ e ≤ 1 := by
    calc
      _ ≤ (3136 * (2 : ℝ) ^ d) * ρ ^ (-(g + η + v)) * ρ ^ (ζ * e) :=
        mul_le_mul_of_nonneg_left hzoom (by positivity)
      _ = (3136 * (2 : ℝ) ^ d) * ρ ^ (ζ * e - g - η - v) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 2
        ring
      _ ≤ (3136 * (2 : ℝ) ^ d) * ρ ^ (ζ * e / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (by positivity)
      _ ≤ 1 := hcost
  have hwbound : w ^ t ≤ ρ ^ t * R ^ (-t) := by
    have hh := Real.rpow_le_rpow (mul_pos hw hR).le hproduct ht
    rw [Real.mul_rpow hw.le hR.le] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hR.le (-t))
    have hcancel : R ^ t * R ^ (-t) = 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    simpa only [mul_assoc, hcancel, mul_one] using hh'
  have hAK : A * K = (2 : ℝ) ^ d * ρ ^ (-(η + v)) * w ^ t := by
    dsimp [A, K]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hw.le]
    calc
      _ = (2 : ℝ) ^ d * (ρ ^ (-η) * ρ ^ (-v)) * (w ^ d * w ^ (-(d - t))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hρ, ← Real.rpow_add hw]
        congr 2 <;> ring
  have hmatched : E * (A * K) ≤ H := by
    rw [hAK]
    calc
      _ ≤ E * ((2 : ℝ) ^ d * ρ ^ (-(η + v)) * (ρ ^ t * R ^ (-t))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hwbound (by positivity)) (by dsimp [E]; positivity)
      _ = ((3136 * (2 : ℝ) ^ d) * ρ ^ (-(g + η + v)) * R ^ e) * H := by
        dsimp [E, H]
        have hρpowers : ρ ^ (-(t + g)) * ρ ^ (-(η + v)) * ρ ^ t =
            ρ ^ (-(g + η + v)) := by
          rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
          congr 1
          ring
        have hRpowers : R ^ e * R ^ (-(t + e)) = R ^ (-t) := by
          rw [← Real.rpow_add hR]
          congr 1
          ring
        rw [show (ρ ^ (-(t + g)) * M) *
            ((2 : ℝ) ^ d * ρ ^ (-(η + v)) * (ρ ^ t * R ^ (-t))) =
            (2 : ℝ) ^ d * (ρ ^ (-(t + g)) * ρ ^ (-(η + v)) * ρ ^ t) *
              R ^ (-t) * M by ring, hρpowers]
        rw [show (3136 * (2 : ℝ) ^ d * ρ ^ (-(g + η + v)) * R ^ e) *
            (1 / 3136 * R ^ (-(t + e)) * M) =
            (2 : ℝ) ^ d * ρ ^ (-(g + η + v)) *
              (R ^ e * R ^ (-(t + e))) * M by ring, hRpowers]
      _ ≤ 1 * H := mul_le_mul_of_nonneg_right hreserve hH
      _ = H := one_mul H
  apply (mul_le_mul_iff_of_pos_right (mul_pos hA hK)).mp
  calc
    E * (A * K) ≤ H := hmatched
    _ ≤ A * K * U := hHK
    _ = U * (A * K) := by ring

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
