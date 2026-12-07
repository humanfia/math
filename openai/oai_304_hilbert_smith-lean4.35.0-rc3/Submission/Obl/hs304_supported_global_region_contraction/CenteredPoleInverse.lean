-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CenteredPoleInverse.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o194, session x1018, commit 88ce3de1.
-- Source: Submission/Obl/hs304_geometric_pole_rows/CenteredPoleInverse.lean. Existing attribution follows.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredPoleContraction

set_option autoImplicit false

namespace Submission.Obl.hs304_supported_global_region_contraction.CenteredPole

open scoped InnerProductSpace

noncomputable section

def inverseDenominator (b s : ℝ) : ℝ := (1 - s) + b ^ 2 * (1 + s)
def inverseWeight (b s : ℝ) : ℝ := (b ^ 2 - 1) + (1 - b) ^ 2 * s

def transformedInner (b s : ℝ) : ℝ := (2 * b * s + weight b s) / denominator b s
def inverseTransformedInner (b s : ℝ) : ℝ :=
  (2 * b * s + inverseWeight b s) / inverseDenominator b s

theorem inverseDenominator_transformed (b s : ℝ) (hd : denominator b s ≠ 0) :
    inverseDenominator b (transformedInner b s) = 4 * b ^ 2 / denominator b s := by
  dsimp [inverseDenominator, transformedInner]
  field_simp [hd]
  dsimp [denominator, weight]
  ring

theorem denominator_inverseTransformed (b s : ℝ) (hd : inverseDenominator b s ≠ 0) :
    denominator b (inverseTransformedInner b s) = 4 * b ^ 2 / inverseDenominator b s := by
  dsimp [denominator, inverseTransformedInner]
  field_simp [hd]
  dsimp [inverseDenominator, inverseWeight]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unscale (b : ℝ) (c x : E) : E :=
  (inverseDenominator b ⟪x, c⟫_ℝ)⁻¹ •
    ((2 * b) • x + inverseWeight b ⟪x, c⟫_ℝ • c)

theorem scale_linear (b : ℝ) (c x : E) :
    scale b c x = ((denominator b ⟪x, c⟫_ℝ)⁻¹ * (2 * b)) • x +
      ((denominator b ⟪x, c⟫_ℝ)⁻¹ * weight b ⟪x, c⟫_ℝ) • c := by
  simp only [scale, smul_add, smul_smul]

theorem unscale_linear (b : ℝ) (c x : E) :
    unscale b c x = ((inverseDenominator b ⟪x, c⟫_ℝ)⁻¹ * (2 * b)) • x +
      ((inverseDenominator b ⟪x, c⟫_ℝ)⁻¹ * inverseWeight b ⟪x, c⟫_ℝ) • c := by
  simp only [unscale, smul_add, smul_smul]

theorem inner_scale (b : ℝ) (c x : E) (hc : ‖c‖ = 1) :
    ⟪scale b c x, c⟫_ℝ = transformedInner b ⟪x, c⟫_ℝ := by
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  simp only [scale, real_inner_smul_left, inner_add_left, hcc, mul_one,
    transformedInner, div_eq_mul_inv]
  ring

theorem inner_unscale (b : ℝ) (c x : E) (hc : ‖c‖ = 1) :
    ⟪unscale b c x, c⟫_ℝ = inverseTransformedInner b ⟪x, c⟫_ℝ := by
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  simp only [unscale, real_inner_smul_left, inner_add_left, hcc, mul_one,
    inverseTransformedInner, div_eq_mul_inv]
  ring

/-- The pole contraction has an actual rational left inverse whenever the
scale is nonzero. No elimination of source coordinates is involved. -/
theorem unscale_scale (b : ℝ) (c x : E) (hc : ‖c‖ = 1) (hb : b ≠ 0)
    (hd : denominator b ⟪x, c⟫_ℝ ≠ 0) : unscale b c (scale b c x) = x := by
  let s := ⟪x, c⟫_ℝ
  change denominator b s ≠ 0 at hd
  have he := inverseDenominator_transformed b s hd
  have h₁ : ((inverseDenominator b (transformedInner b s))⁻¹ * (2 * b)) *
      ((denominator b s)⁻¹ * (2 * b)) = 1 := by
    rw [he]
    field_simp [hd, hb]
    ring
  have h₂ : ((inverseDenominator b (transformedInner b s))⁻¹ * (2 * b)) *
        ((denominator b s)⁻¹ * weight b s) +
      (inverseDenominator b (transformedInner b s))⁻¹ *
        inverseWeight b (transformedInner b s) = 0 := by
    rw [he]
    dsimp only [transformedInner, inverseWeight]
    field_simp [hd, hb]
    dsimp [denominator, weight]
    ring
  rw [unscale_linear, inner_scale b c x hc, scale_linear]
  simp only [smul_add, smul_smul, add_assoc, ← add_smul]
  change ( _ : ℝ) • x + ( _ : ℝ) • c = x
  rw [h₁, h₂, one_smul, zero_smul, add_zero]

/-- The same rational inverse is also a right inverse on its domain. -/
theorem scale_unscale (b : ℝ) (c x : E) (hc : ‖c‖ = 1) (hb : b ≠ 0)
    (hd : inverseDenominator b ⟪x, c⟫_ℝ ≠ 0) : scale b c (unscale b c x) = x := by
  let s := ⟪x, c⟫_ℝ
  change inverseDenominator b s ≠ 0 at hd
  have he := denominator_inverseTransformed b s hd
  have h₁ : ((denominator b (inverseTransformedInner b s))⁻¹ * (2 * b)) *
      ((inverseDenominator b s)⁻¹ * (2 * b)) = 1 := by
    rw [he]
    field_simp [hd, hb]
    ring
  have h₂ : ((denominator b (inverseTransformedInner b s))⁻¹ * (2 * b)) *
        ((inverseDenominator b s)⁻¹ * inverseWeight b s) +
      (denominator b (inverseTransformedInner b s))⁻¹ *
        weight b (inverseTransformedInner b s) = 0 := by
    rw [he]
    dsimp only [inverseTransformedInner, weight]
    field_simp [hd, hb]
    dsimp [inverseDenominator, inverseWeight]
    ring
  rw [scale_linear, inner_unscale b c x hc, unscale_linear]
  simp only [smul_add, smul_smul, add_assoc, ← add_smul]
  change ( _ : ℝ) • x + ( _ : ℝ) • c = x
  rw [h₁, h₂, one_smul, zero_smul, add_zero]

end
end Submission.Obl.hs304_supported_global_region_contraction.CenteredPole
