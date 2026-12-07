-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredPoleContraction.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o194, session x1018, commit 88ce3de1.
-- Source: Submission/Obl/hs304_geometric_pole_rows/CenteredPoleContraction.lean. Existing attribution follows.
-- Generalizes the fixed-pole coordinates of this LOT tree, o194, session x0978,
-- PoleContractionCoordinates.lean (994350e). The centered formula, inner-product
-- proofs and halfspace preservation are developed here.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction.CenteredPole

open scoped InnerProductSpace

noncomputable section

/-- The denominator of rational contraction towards a unit center. -/
def denominator (b s : ℝ) : ℝ := b ^ 2 * (1 - s) + (1 + s)

/-- The coefficient of the fixed center in the rational contraction. -/
def weight (b s : ℝ) : ℝ := (1 - b ^ 2) + (1 - b) ^ 2 * s

theorem denominator_pos (b s : ℝ) (hs₀ : -1 < s) (hs₁ : s ≤ 1) :
    0 < denominator b s := by
  have h := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hs₁)
  dsimp [denominator]
  linarith

theorem weight_nonneg (b s : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (hs : -1 ≤ s) :
    0 ≤ weight b s := by
  have h₁ : 0 ≤ 1 - b := sub_nonneg.mpr hb₁
  have h₂ : 0 ≤ s + 1 := by linarith
  have h := mul_nonneg h₁ (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb₀)
    (mul_nonneg h₁ h₂))
  convert h using 1 <;> dsimp [weight] <;> ring

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A rational pole contraction with an arbitrary center. At b=1 this is
the identity; at b=0 it is constant at the center. -/
def scale (b : ℝ) (c x : E) : E :=
  (denominator b ⟪x, c⟫_ℝ)⁻¹ • ((2 * b) • x + weight b ⟪x, c⟫_ℝ • c)

theorem scale_one (c x : E) : scale 1 c x = x := by
  norm_num [scale, denominator, weight, ← mul_smul]

theorem scale_zero (c x : E) (hs : -1 < ⟪x, c⟫_ℝ) : scale 0 c x = c := by
  have h : 1 + ⟪x, c⟫_ℝ ≠ 0 := by linarith
  simp [scale, denominator, weight, ← mul_smul, h]

/-- Positive linear halfspaces containing both x and c are preserved
throughout this rational contraction. -/
theorem positive_linear_scale (b : ℝ) (c x : E) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hs₀ : -1 < ⟪x, c⟫_ℝ) (hs₁ : ⟪x, c⟫_ℝ ≤ 1)
    (l : E →ₗ[ℝ] ℝ) (hc : 0 < l c) (hx : 0 < l x) :
    0 < l (scale b c x) := by
  by_cases hb : b = 0
  · simpa only [hb, scale_zero c x hs₀] using hc
  have hbpos : 0 < b := lt_of_le_of_ne hb₀ (Ne.symm hb)
  simp only [scale, map_smul, map_add, smul_eq_mul]
  apply mul_pos (inv_pos.mpr (denominator_pos b _ hs₀ hs₁))
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) hbpos) hx)
    (mul_nonneg (weight_nonneg b _ hb₀ hb₁ hs₀.le) hc.le)

/-- The rational formula preserves the actual unit sphere. -/
theorem norm_scale (b : ℝ) (c x : E) (hc : ‖c‖ = 1) (hx : ‖x‖ = 1)
    (hd : denominator b ⟪x, c⟫_ℝ ≠ 0) : ‖scale b c x‖ = 1 := by
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [scale, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, hcc, hxx, real_inner_comm x c]
  field_simp [hd]
  dsimp [denominator, weight]
  ring

end InnerProduct
end
end Submission.Obl.hs304_supported_global_region_contraction.CenteredPole
