-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/DimensionStability.lean.
-- Adapted from this tree, o005 branches x0093/x0114.
import Submission.Lib.BR3AffineGain.Affine.EpsilonRanges

attribute [local simp]
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
  Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
  Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

open Submission.Lib.BR3Incidence

/-- A small dimension increase can be paid for by a loss in the normalized
counting constant, since the relevant radii are at least the fine scale. -/
theorem nonconcentrated_dimension_with_loss {E : Type*} [PseudoMetricSpace E]
    {ρ d₀ d₁ η₀ η₁ : ℝ} {P : Finset E} (hρ : 0 < ρ)
    (hη : η₀ ≤ η₁) (hd : d₁ ≤ d₀ + (η₁ - η₀))
    (h : Nonconcentrated ρ d₀ (ρ ^ (-η₀)) P) :
    Nonconcentrated ρ d₁ (ρ ^ (-η₁)) P := by
  classical
  intro z r hr hr1
  have hrpos : 0 < r := hρ.trans_le hr
  have hgap : 0 ≤ η₁ - η₀ := sub_nonneg.mpr hη
  have hfactor : ρ ^ (-η₀) * r ^ d₀ ≤ ρ ^ (-η₁) * r ^ d₁ := by
    calc
      _ = ρ ^ (-η₁) * (ρ ^ (η₁ - η₀) * r ^ d₀) := by
        rw [← mul_assoc, ← Real.rpow_add hρ]
        congr 1
        congr 1
        ring
      _ ≤ ρ ^ (-η₁) * (r ^ (η₁ - η₀) * r ^ d₀) := by
        gcongr
      _ = ρ ^ (-η₁) * r ^ (d₀ + (η₁ - η₀)) := by
        rw [← Real.rpow_add hrpos]
        congr 1
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hrpos hr1 hd) (by positivity)
  exact (h z r hr hr1).trans (mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _))

/-- A fixed gain remains valid in a neighborhood below its point dimension.
The gain exponent and output constant can be kept unchanged. -/
theorem DimensionGain.stable_below {s d e : ℝ} (h : DimensionGain s d e) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ d' : ℝ, d - ν ≤ d' → DimensionGain s d' e := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ := h
  refine ⟨η / 2, by positivity, ?_⟩
  intro d' hd'
  refine ⟨η / 2, min 1 D, c, by positivity, lt_min zero_lt_one hD, hc, ?_⟩
  intro ρ hρ hρD M P T hcfg
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hw := hcfg.weaken hρ hρ1 (show η / 2 ≤ η by linarith) le_rfl le_rfl
  have hPn : Nonconcentrated ρ d (ρ ^ (-η)) P :=
    nonconcentrated_dimension_with_loss hρ (by linarith) (by linarith) hcfg.point_nc
  exact hest ρ hρ (hρD.trans_le (min_le_right _ _)) M P T
    ⟨hw.nonempty, hw.point_bound, hw.point_sep, hPn, hw.card_lower, hw.card_upper,
      hw.line_bound, hw.line_sep, hw.line_nc, hw.incident⟩

/-- The bush input gives one fixed gain throughout an interval of point
dimensions extending strictly below one. -/
theorem dimension_gain_near_one_of_bush (h : SetBushInput) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ e ν : ℝ, 0 < e ∧ 0 < ν ∧ ∀ d : ℝ, 1 - ν ≤ d → DimensionGain s d e := by
  obtain ⟨e, he, hgain⟩ := dimension_gain_ge_one_of_bush h hs hs1 (d := 1) le_rfl
  obtain ⟨ν, hν, hstable⟩ := hgain.stable_below
  exact ⟨e, ν, he, hν, hstable⟩

end Submission.Lib.BR3AffineGain.Affine.NormalChart
