/-
Adapted from: here:o204
Original file: Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/NativeScaleChoice.lean.
Any earlier attribution is retained below.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A positive native exponent can respect the source window, final gain
and any prescribed original-mass reserve simultaneously. -/

namespace Submission.Lib.K4NativePreparationNumerics

theorem exists_native_scale_exponent {κ₁ η gain sourceWidth reserve : ℝ}
    (hκ₁ : 0 < κ₁) (hη : 0 < η) (hgain : 0 < gain)
    (hsource : 0 < sourceWidth) (hreserve : 0 < reserve) :
    ∃ ub : ℝ, 0 < ub ∧ ub ≤ η ∧ ub ≤ gain ∧ ub ≤ κ₁ * sourceWidth ∧
      (7 + 458752 * sourceWidth) * ub ≤ reserve := by
  let bound := min η (min gain (min (κ₁ * sourceWidth)
    (reserve / (100000000 * (1 + sourceWidth)))))
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  let ub := bound / 100
  have hub : ub ≤ bound := by dsimp only [ub]; linarith
  have hηb : bound ≤ η := min_le_left _ _
  have hgb : bound ≤ gain := (min_le_right _ _).trans (min_le_left _ _)
  have hsb : bound ≤ κ₁ * sourceWidth :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrb : bound ≤ reserve / (100000000 * (1 + sourceWidth)) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpaid : ub * (100000000 * (1 + sourceWidth)) ≤ reserve :=
    (le_div_iff₀ (by positivity)).mp (hub.trans hrb)
  refine ⟨ub, by dsimp only [ub]; positivity, hub.trans hηb,
    hub.trans hgb, hub.trans hsb, ?_⟩
  have hcoefficient : 7 + 458752 * sourceWidth ≤ 100000000 * (1 + sourceWidth) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hcoefficient (by dsimp only [ub]; positivity)).trans
    (by nlinarith [hpaid])

theorem native_scale_determinant_budget {ub δ₀ L η gain : ℝ}
    (hub : 0 < ub) (hδ : δ₀ ≤ ub / 800) (hL : 0 ≤ L)
    (hη : ub ≤ η) (hgain : ub ≤ gain) :
    2 * δ₀ * L ≤ ub * L ∧
      δ₀ * L + (ub * L) / 32 + (ub / 8) * L ≤ (ub * L) / 4 ∧
      (ub * L) / 16 ≤ η * L ∧ ub / 8 ≤ 4 * gain := by
  have hδL := mul_le_mul_of_nonneg_right hδ hL
  have hηL := mul_le_mul_of_nonneg_right hη hL
  have hubL := mul_nonneg hub.le hL
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by linarith⟩

theorem native_fine_anchor_exponent_budget {κ₁ sourceWidth ub δ₀ window : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hub : 0 ≤ ub) (hubSource : ub ≤ κ₁ * sourceWidth)
    (hδ : δ₀ ≤ ub / 800) (hwindow : 2 * sourceWidth ≤ window) :
    ub / 4 + 4 * δ₀ ≤ κ₁ * window := by
  have h := mul_le_mul_of_nonneg_left hwindow hκ₁
  nlinarith

theorem native_original_sample_exponent_budget {sourceWidth ub reserve L : ℝ}
    (hreserve : (7 + 458752 * sourceWidth) * ub ≤ reserve) (hL : 0 ≤ L) :
    6 * (ub * L) + 7 * (65536 * sourceWidth * (ub * L)) + ub * L ≤ reserve * L := by
  have h := mul_le_mul_of_nonneg_right hreserve hL
  nlinarith

end Submission.Lib.K4NativePreparationNumerics
