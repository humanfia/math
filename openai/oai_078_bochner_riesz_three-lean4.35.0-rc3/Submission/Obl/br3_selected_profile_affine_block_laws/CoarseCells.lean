/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoarseCells.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CoarseCells.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_fixed_shape_cap_standardization.Geometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization

abbrev CoarseCell := (ℤ × ℤ) × (ℤ × ℤ)

/-- At a fixed earlier time, the coarse frame is the fixed Cartesian frame.
The label is determined by the particle and that time alone. -/
noncomputable def coarseCell (s P c₀ : ℝ) (V A : ℂ) : CoarseCell :=
  (gridIndex s V, gridIndex (s * P) (A + c₀ • V))

noncomputable def coarseCellMenu (s P c c₀ : ℝ) (z w : ℂ) : Finset CoarseCell :=
  gridMenu s z ×ˢ gridMenu (s * P) (w + (c₀ - c) • z)

theorem coarseCellMenu_card (s P c c₀ : ℝ) (z w : ℂ) :
    (coarseCellMenu s P c c₀ z w).card = 14641 := by
  simp only [coarseCellMenu, card_product, gridMenu_card]

/-- An endpoint aperture determines the earlier coarse spatial cells up to
an absolute list. Centers of apertures need not be bounded. -/
theorem coarseCell_mem_menu {s F P Q c c₀ : ℝ} {V A z w r : ℂ}
    (hs : 0 < s) (hP : 0 < P) (hFs : F ≤ s) (hQP : Q ≤ P)
    (hr : ‖r‖ = 1) (hshift : |c₀ - c| ≤ P)
    (hv : InRectangle V z r s F)
    (hx : InRectangle (A + c • V) w r (s * Q) (F * Q)) :
    coarseCell s P c₀ V A ∈ coarseCellMenu s P c c₀ z w := by
  have hF : 0 ≤ F := (abs_nonneg _).trans hv.2
  have hx' : InRectangle (A + c • V) w r (s * P) (F * P) :=
    ⟨hx.1.trans (mul_le_mul_of_nonneg_left hQP hs.le),
      hx.2.trans (mul_le_mul_of_nonneg_left hQP hF)⟩
  have hmove := rectangle_shift_time hshift hv hx'
  have hvnorm := rectangle_norm_le hr hv
  have hxnorm := rectangle_norm_le hr hmove
  exact mem_product.mpr
    ⟨gridIndex_mem_menu hs (by linarith),
      gridIndex_mem_menu (mul_pos hs hP) (by nlinarith)⟩

/-- The actual cells give bounded conditional particle coordinates. -/
theorem coarseCell_normalized_bounds {s P : ℝ} (hs : 0 < s) (hP : 0 < P)
    (c₀ : ℝ) (V A : ℂ) :
    ‖rescale s (gridOrigin s (coarseCell s P c₀ V A).1) V‖ ≤ 2 ∧
      ‖rescale (s * P) (gridOrigin (s * P) (coarseCell s P c₀ V A).2)
        (A + c₀ • V)‖ ≤ 2 :=
  ⟨grid_rescale_norm hs V, grid_rescale_norm (mul_pos hs hP) (A + c₀ • V)⟩

/-- Local coordinates use one spatial scaling on both columns, with the
additional duration scaling on position. The moving anchor is explicit. -/
theorem coarseCell_local_trajectory (s P c c₀ : ℝ) (v₀ x₀ V A : ℂ) :
    rescale (s * P) x₀ (A + c₀ • V) +
        ((c - c₀) / P) • rescale s v₀ V =
      rescale (s * P) (x₀ + (c - c₀) • v₀) (A + c • V) := by
  simp only [rescale, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_div, Complex.ofReal_sub, mul_inv_rev]
  ring

/-- The final position rectangle transforms in exactly the same frame as
the velocity rectangle, and keeps its original center after moving-anchor
normalization. -/
theorem coarseCell_local_position_iff {s P : ℝ} (hs : 0 < s) (hP : 0 < P)
    (c c₀ : ℝ) (v₀ x₀ V A w r : ℂ) (B F : ℝ) :
    InRectangle
      (rescale (s * P) x₀ (A + c₀ • V) +
        ((c - c₀) / P) • rescale s v₀ V)
      (rescale (s * P) (x₀ + (c - c₀) • v₀) w) r B F ↔
        InRectangle (A + c • V) w r ((s * P) * B) ((s * P) * F) := by
  rw [coarseCell_local_trajectory]
  exact rectangle_rescale_iff (mul_pos hs hP) _ _ _ _ _ _

/-- Both normalized endpoint rectangles have the advertised common frame
and the exact quotient widths. -/
theorem coarseCell_local_compatibility {s P : ℝ} (hs : 0 < s) (hP : 0 < P)
    (F Q c c₀ : ℝ) (v₀ x₀ V A z w r : ℂ)
    (hv : InRectangle V z r s F)
    (hx : InRectangle (A + c • V) w r (s * Q) (F * Q)) :
    InRectangle (rescale s v₀ V) (rescale s v₀ z) r 1 (F / s) ∧
      InRectangle
        (rescale (s * P) x₀ (A + c₀ • V) + ((c - c₀) / P) • rescale s v₀ V)
        (rescale (s * P) (x₀ + (c - c₀) • v₀) w) r
        (Q / P) ((F / s) * (Q / P)) := by
  constructor
  · apply (rectangle_rescale_iff hs v₀ V z r 1 (F / s)).mpr
    simpa only [mul_one, mul_div_cancel₀ _ hs.ne'] using hv
  · apply (coarseCell_local_position_iff hs hP c c₀ v₀ x₀ V A w r
      (Q / P) ((F / s) * (Q / P))).mpr
    have hB : (s * P) * (Q / P) = s * Q := by field_simp
    have hF : (s * P) * (F / s * (Q / P)) = F * Q := by field_simp
    rwa [hB, hF]

end Submission.Obl.br3_selected_profile_affine_block_laws
