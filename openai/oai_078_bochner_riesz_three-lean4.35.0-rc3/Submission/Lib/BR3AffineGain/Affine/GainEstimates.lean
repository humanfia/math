-- Packaged from this workspace: origin/x0093-affine_lib, commit 24b3c6c64b85, Submission/Lib/BR3AffineFurstenberg/GainEstimates.lean.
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

/-- A fixed incidence gain implies the sharp-form estimate whenever the
requested output loss fits within that gain. -/
theorem estimate_of_dimension_gain {s d e α : ℝ} (h : DimensionGain s d e)
    (hα : sharpExponent s d ≤ s + e + α) : Estimate s d α := by
  classical
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ := h
  refine ⟨η, min 1 D, c, hη, lt_min zero_lt_one hD, hc, ?_⟩
  intro ρ hρ hρD P M T hcfg
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hp : ρ ^ (-sharpExponent s d + α) ≤ ρ ^ (-s - e) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hc.le) hcfg.mass_nonneg).trans
      (hest ρ hρ (hρD.trans_le (min_le_right _ _)) M P T hcfg)

/-- The two-line estimate handles every output loss strictly above its
deficit from the sharp exponent. -/
theorem estimate_of_wolff {s d α : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hα : sharpExponent s d < d / 2 + α) : Estimate s d α := by
  classical
  let β := (d / 2 + α - sharpExponent s d) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ :=
    Submission.Lib.BR3Wolff.wolff_estimate s d β hs hd hβ
  refine ⟨η, min 1 D, c, hη, lt_min zero_lt_one hD, hc, ?_⟩
  intro ρ hρ hρD P M T hcfg
  have hρ1 : ρ ≤ 1 := (hρD.trans_le (min_le_left _ _)).le
  have hp : ρ ^ (-sharpExponent s d + α) ≤ ρ ^ (-d / 2 + β) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by dsimp [β]; linarith)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hc.le) hcfg.mass_nonneg).trans
      (hest ρ hρ (hρD.trans_le (min_le_right _ _)) P M T hcfg)

/-- At point dimension two the two-line bound reaches the full requested
exponent, with every positive output loss. -/
theorem estimate_at_two {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    Estimate s 2 α := by
  apply estimate_of_wolff hs (by norm_num : (0 : ℝ) < 2)
  have hχ : sharpExponent s 2 ≤ 1 := min_le_left _ _
  linarith

end Submission.Lib.BR3AffineGain.Affine.NormalChart
