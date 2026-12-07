import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundedAbs, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:11-14, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
/-- A smooth replacement for absolute value, agreeing with it outside `[-a,a]`.
Its strictly positive value separates the two resolved sheets. -/
noncomputable def roundedAbs (a u : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + a ^ 2 * Real.smoothTransition (1 - u ^ 2 / a ^ 2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundedAbs_radicand_pos, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:16-22, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem roundedAbs_radicand_pos {a : ℝ} (ha : 0 < a) (u : ℝ) :
    0 < u ^ 2 + a ^ 2 * Real.smoothTransition (1 - u ^ 2 / a ^ 2) := by
  by_cases hu : u = 0
  · subst u
    simpa using sq_pos_of_pos ha
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu)
      (mul_nonneg (sq_nonneg a) (Real.smoothTransition.nonneg _))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundedAbs_pos, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:24-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem roundedAbs_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < roundedAbs a u :=
  Real.sqrt_pos.mpr (roundedAbs_radicand_pos ha u)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.contDiff_roundedAbs, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:27-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem contDiff_roundedAbs {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (↑(⊤ : ENat)) (roundedAbs a) := by
  apply ContDiff.sqrt
  · exact (contDiff_id.pow 2).add
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub ((contDiff_id.pow 2).div_const (a ^ 2)))))
  · exact fun u => (roundedAbs_radicand_pos ha u).ne'

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundedAbs_sq, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:35-37, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem roundedAbs_sq {a : ℝ} (ha : 0 < a) (u : ℝ) :
    roundedAbs a u ^ 2 = u ^ 2 + a ^ 2 * Real.smoothTransition (1 - u ^ 2 / a ^ 2) :=
  Real.sq_sqrt (roundedAbs_radicand_pos ha u).le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundedAbs_eq_abs, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:39-44, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem roundedAbs_eq_abs {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : a ≤ |u|) :
    roundedAbs a u = |u| := by
  have hsq : a ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u]
  have hdiv : 1 ≤ u ^ 2 / a ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by simpa)
  simp [roundedAbs, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hdiv),
    Real.sqrt_sq_eq_abs]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.abs_le_roundedAbs, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:46-51, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem abs_le_roundedAbs {a : ℝ} (ha : 0 < a) (u : ℝ) : |u| ≤ roundedAbs a u := by
  have hsq := roundedAbs_sq ha u
  have hmul := mul_nonneg (sq_nonneg a)
    (Real.smoothTransition.nonneg (1 - u ^ 2 / a ^ 2))
  have hpos := (roundedAbs_pos ha u).le
  nlinarith [sq_abs u, abs_nonneg u]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundedAbs_le_abs_add, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:53-59, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
theorem roundedAbs_le_abs_add {a : ℝ} (ha : 0 < a) (u : ℝ) :
    roundedAbs a u ≤ |u| + a := by
  have hsq := roundedAbs_sq ha u
  have hmul := mul_le_mul_of_nonneg_left
    (Real.smoothTransition.le_one (1 - u ^ 2 / a ^ 2)) (sq_nonneg a)
  have hpos := (roundedAbs_pos ha u).le
  nlinarith [sq_abs u, abs_nonneg u, mul_nonneg ha.le (abs_nonneg u)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.roundG, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/RoundingModel.lean:129-131, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Rounding.lean.
/-- The rounded corner function: its zero set is the corner `min a b = 0, a, b ≥ 0` outside
the strip `|a - b| < ε`, and a smooth arc inside it. -/
noncomputable def roundG (ε a b : ℝ) : ℝ := a + b - roundedAbs ε (a - b)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
