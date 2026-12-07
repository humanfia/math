/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/StripGridPredictions.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.AffineGridGeometry
import Submission.Lib.BR3OriginalMiddle.FiniteBlockBinProduct
import Submission.Lib.BR3OriginalMiddle.StripCoordinateGeometry

namespace Submission.Lib.BR3OriginalMiddle

open Finset FiniteBlocks
open scoped Classical

/-- A bounded linear combination of two scalar bins has a uniformly
bounded prediction list, including an additional known rounding error. -/
theorem linear_bin_prediction_with_error {ρ u v x y z : ℝ}
    (hρ : 0 < ρ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (E : ℕ)
    (herror : |z - (u * x + v * y)| ≤ (E : ℝ) * ρ) :
    bin ρ z ∈ Icc
      (⌊u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ)⌋ - (E + 2 : ℕ))
      (⌊u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ)⌋ + (E + 2 : ℕ)) := by
  have hround : |u * x + v * y - ρ *
      (u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ))| ≤ 2 * ρ := by
    calc
      _ = |u * (x - (bin ρ x : ℝ) * ρ) + v * (y - (bin ρ y : ℝ) * ρ)| := by congr 1; ring
      _ ≤ |u| * |x - (bin ρ x : ℝ) * ρ| + |v| * |y - (bin ρ y : ℝ) * ρ| := by
        simpa only [abs_mul] using abs_add_le
          (u * (x - (bin ρ x : ℝ) * ρ)) (v * (y - (bin ρ y : ℝ) * ρ))
      _ ≤ 1 * ρ + 1 * ρ := add_le_add
        (mul_le_mul hu (abs_sub_bin_le hρ x) (abs_nonneg _) (by norm_num))
        (mul_le_mul hv (abs_sub_bin_le hρ y) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have hdist : |z - ρ * (u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ))| ≤
      ((E : ℝ) + 2) * ρ := by
    calc
      _ ≤ |z - (u * x + v * y)| + |u * x + v * y -
        ρ * (u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ))| := abs_sub_le _ _ _
      _ ≤ (E : ℝ) * ρ + 2 * ρ := add_le_add herror hround
      _ = _ := by ring
  have hdiv : |z / ρ - (u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ))| ≤ (E + 2 : ℕ) := by
    rw [show z / ρ - (u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ)) =
      (z - ρ * (u * (bin ρ x : ℝ) + v * (bin ρ y : ℝ))) / ρ by field_simp]
    rw [abs_div, abs_of_pos hρ]
    apply (div_le_iff₀ hρ).mpr
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hdist
  exact floor_mem_integer_neighbors (E + 2) hdiv

noncomputable def stripRotationCover (u v : ℝ) (a : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Icc (⌊u * (a.1 : ℝ) + v * (a.2 : ℝ)⌋ - 2)
    (⌊u * (a.1 : ℝ) + v * (a.2 : ℝ)⌋ + 2)) ×ˢ
  (Icc (⌊v * (a.1 : ℝ) - u * (a.2 : ℝ)⌋ - 2)
    (⌊v * (a.1 : ℝ) - u * (a.2 : ℝ)⌋ + 2))

theorem stripRotationCover_card (u v : ℝ) (a : ℤ × ℤ) :
    (stripRotationCover u v a).card = 25 := by
  have hcard (k : ℤ) : (Icc (k - 2) (k + 2)).card = 5 := by rw [Int.card_Icc]; omega
  rw [stripRotationCover, Finset.card_product, hcard, hcard]

/-- A rotated middle-coordinate cell is predicted by the original
joint cell by a list of twenty-five cells. -/
theorem strip_rotation_bin_prediction {ρ u v : ℝ} (hρ : 0 < ρ)
    (hunit : u ^ 2 + v ^ 2 = 1) (y w : ℝ) :
    (bin ρ (stripAlong u v 0 0 y w), bin ρ (stripNormal u v 0 0 y w)) ∈
      stripRotationCover u v (bin ρ y, bin ρ w) := by
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  rw [stripRotationCover, mem_product]
  constructor
  · simpa only [stripAlong, sub_zero, Nat.zero_add, Nat.cast_ofNat] using
      linear_bin_prediction_with_error hρ hu hv 0 (by simp)
  · simpa only [stripNormal, sub_zero, neg_mul, ← sub_eq_add_neg, Nat.zero_add, Nat.cast_ofNat] using
      linear_bin_prediction_with_error (u := v) (v := -u) (x := y) (y := w)
        (z := v * y + (-u) * w) hρ hv (by simpa only [abs_neg] using hu) 0
        (by simp)

/-- The inverse rotation has the same fixed prediction bound. -/
theorem strip_rotation_bin_reverse_prediction {ρ u v : ℝ} (hρ : 0 < ρ)
    (hunit : u ^ 2 + v ^ 2 = 1) (y w : ℝ) :
    (bin ρ y, bin ρ w) ∈ stripRotationCover u v
      (bin ρ (stripAlong u v 0 0 y w), bin ρ (stripNormal u v 0 0 y w)) := by
  have h := strip_rotation_bin_prediction hρ hunit
    (stripAlong u v 0 0 y w) (stripNormal u v 0 0 y w)
  have hY : stripAlong u v 0 0 (stripAlong u v 0 0 y w) (stripNormal u v 0 0 y w) = y := by
    simpa only [stripAlong, sub_zero] using strip_inverse_time hunit 0 0 y w
  have hW : stripNormal u v 0 0 (stripAlong u v 0 0 y w) (stripNormal u v 0 0 y w) = w := by
    simpa only [stripNormal, sub_zero] using strip_inverse_normal hunit 0 0 y w
  simpa only [hY, hW] using h

noncomputable def stripEnlargedCellCover (u v : ℝ) (a : ℤ × ℤ) :
    Finset ((ℤ × ℤ) × ℤ) :=
  {a} ×ˢ Icc (⌊v * (a.1 : ℝ) - u * (a.2 : ℝ)⌋ - 3)
    (⌊v * (a.1 : ℝ) - u * (a.2 : ℝ)⌋ + 3)

theorem stripEnlargedCellCover_card (u v : ℝ) (a : ℤ × ℤ) :
    (stripEnlargedCellCover u v a).card = 7 := by
  have hcard (k : ℤ) : (Icc (k - 3) (k + 3)).card = 7 := by rw [Int.card_Icc]; omega
  rw [stripEnlargedCellCover, Finset.card_product, card_singleton, one_mul, hcard]

/-- Adding a nearby rotated normal bin to an old joint middle cell
costs a list of seven values. The near equality follows from the thin
parameter strip in the parallel-label change. -/
theorem strip_enlarged_cell_prediction {ρ u v y w n : ℝ} (hρ : 0 < ρ)
    (hunit : u ^ 2 + v ^ 2 = 1)
    (hnear : |n - stripNormal u v 0 0 y w| ≤ ρ) :
    ((bin ρ y, bin ρ w), bin ρ n) ∈ stripEnlargedCellCover u v (bin ρ y, bin ρ w) := by
  rw [stripEnlargedCellCover, mem_product]
  refine ⟨mem_singleton_self _, ?_⟩
  have herror : |n - (v * y + (-u) * w)| ≤ (1 : ℝ) * ρ := by
    simpa only [stripNormal, sub_zero, neg_mul, ← sub_eq_add_neg, one_mul] using hnear
  simpa only [neg_mul, ← sub_eq_add_neg, Nat.reduceAdd, Nat.cast_ofNat] using
    linear_bin_prediction_with_error (u := v) (v := -u) (x := y) (y := w) (z := n) hρ (strip_unit_abs hunit).2
      (by simpa only [abs_neg] using (strip_unit_abs hunit).1) 1
      (by simpa only [Nat.cast_one] using herror)

end Submission.Lib.BR3OriginalMiddle
