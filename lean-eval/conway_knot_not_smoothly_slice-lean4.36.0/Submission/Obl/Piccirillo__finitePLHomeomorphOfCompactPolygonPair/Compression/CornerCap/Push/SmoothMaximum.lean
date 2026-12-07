-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/SmoothMaximum.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingBump, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:12-13, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- A bump supported on the interval of radius δ. -/
def roundingBump (δ t : ℝ) : ℝ := Real.smoothTransition (1 - (t / δ) ^ 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedAbs, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:15-16, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- A smooth replacement for absolute value, equal to it outside the rounding interval. -/
def roundedAbs (δ t : ℝ) : ℝ := Real.sqrt (t ^ 2 + (δ * roundingBump δ t) ^ 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:18-19, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- A smooth maximum which changes only a narrow strip around the diagonal. -/
def roundedMax (δ a b : ℝ) : ℝ := (a + b + roundedAbs δ (a - b)) / 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contDiff_roundingBump, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:21-22, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem contDiff_roundingBump (δ : ℝ) : ContDiff ℝ ∞ (roundingBump δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const δ).pow 2))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingBump_nonneg, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:24-25, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingBump_nonneg (δ t : ℝ) : 0 ≤ roundingBump δ t :=
  Real.smoothTransition.nonneg _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingBump_le_one, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:27-28, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingBump_le_one (δ t : ℝ) : roundingBump δ t ≤ 1 :=
  Real.smoothTransition.le_one _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingBump_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:30-31, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingBump_zero (δ : ℝ) : roundingBump δ 0 = 1 := by
  simp [roundingBump]

attribute [local simp] roundingBump_zero

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingBump_eq_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:33-40, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingBump_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) :
    roundingBump δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 1 ≤ (t / δ) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    nlinarith [sq_abs t]
  linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedAbs_radicand_pos, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:42-47, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundedAbs_radicand_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 < t ^ 2 + (δ * roundingBump δ t) ^ 2 := by
  by_cases ht : t = 0
  · subst t
    simpa using sq_pos_of_pos hδ
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contDiff_roundedAbs, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:49-51, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem contDiff_roundedAbs {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (roundedAbs δ) := by
  exact ((contDiff_id.pow 2).add ((contDiff_const.mul (contDiff_roundingBump δ)).pow 2)).sqrt
    (fun t => ne_of_gt (roundedAbs_radicand_pos hδ t))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedAbs_eq_abs, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:53-55, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundedAbs_eq_abs {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) :
    roundedAbs δ t = |t| := by
  simp [roundedAbs, roundingBump_eq_zero hδ ht, Real.sqrt_sq_eq_abs]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.abs_le_roundedAbs, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:57-60, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem abs_le_roundedAbs (δ t : ℝ) : |t| ≤ roundedAbs δ t := by
  calc
    |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    _ ≤ roundedAbs δ t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedAbs_le, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:62-69, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundedAbs_le {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : roundedAbs δ t ≤ |t| + δ := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (abs_nonneg _) hδ, ?_⟩
  have hb0 := roundingBump_nonneg δ t
  have hb1 := roundingBump_le_one δ t
  have hb : 0 ≤ δ * roundingBump δ t := mul_nonneg hδ hb0
  have hb' : δ * roundingBump δ t ≤ δ := by nlinarith
  nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) hδ]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contDiff_roundedMax, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:71-74, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem contDiff_roundedMax {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => roundedMax δ p.1 p.2) :=
  ((contDiff_fst.add contDiff_snd).add
    ((contDiff_roundedAbs hδ).comp (contDiff_fst.sub contDiff_snd))).div_const 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax_eq_max, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:76-83, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundedMax_eq_max {δ a b : ℝ} (hδ : 0 < δ) (hab : δ ≤ |a - b|) :
    roundedMax δ a b = max a b := by
  rw [roundedMax, roundedAbs_eq_abs hδ hab]
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.max_le_roundedMax, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:85-94, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem max_le_roundedMax (δ a b : ℝ) : max a b ≤ roundedMax δ a b := by
  have h := abs_le_roundedAbs δ (a - b)
  dsimp [roundedMax]
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab]
    have := neg_le_abs (a - b)
    linarith
  · rw [max_eq_left hab]
    have := le_abs_self (a - b)
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax_add, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:106-110, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- Simultaneous translation of the two heights translates their smooth maximum. -/
theorem roundedMax_add (δ a b t : ℝ) :
    roundedMax δ (a + t) (b + t) = roundedMax δ a b + t := by
  simp only [roundedMax, add_sub_add_right_eq_sub]
  ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax_nonpos, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:141-143, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- The rounding remains inside the original two nonpositive half-spaces. -/
theorem roundedMax_nonpos {δ a b : ℝ} (h : roundedMax δ a b ≤ 0) : a ≤ 0 ∧ b ≤ 0 :=
  max_le_iff.mp ((max_le_roundedMax δ a b).trans h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingShift, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:145-146, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- The distance moved along the diagonal when rounding a corner. -/
def roundingShift (δ t : ℝ) : ℝ := (roundedAbs δ t - |t|) / 2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.continuous_roundingShift, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:148-151, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem continuous_roundingShift (δ : ℝ) : Continuous (roundingShift δ) := by
  unfold roundingShift roundedAbs
  have hb := (contDiff_roundingBump δ).continuous
  fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingShift_nonneg, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:153-155, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingShift_nonneg (δ t : ℝ) : 0 ≤ roundingShift δ t := by
  dsimp [roundingShift]
  linarith [abs_le_roundedAbs δ t]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingShift_le, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:157-159, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingShift_le {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : roundingShift δ t ≤ δ / 2 := by
  dsimp [roundingShift]
  linarith [roundedAbs_le hδ t]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundingShift_eq_zero, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:161-163, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundingShift_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) :
    roundingShift δ t = 0 := by
  simp [roundingShift, roundedAbs_eq_abs hδ ht]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.roundedMax_eq_max_add_shift, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothMaximum.lean:165-172, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
theorem roundedMax_eq_max_add_shift (δ a b : ℝ) :
    roundedMax δ a b = max a b + roundingShift δ (a - b) := by
  dsimp [roundedMax, roundingShift]
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
