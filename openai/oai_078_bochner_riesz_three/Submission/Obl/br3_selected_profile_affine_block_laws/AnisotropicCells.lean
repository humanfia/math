/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicCells.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseCells
import Submission.Obl.br3_particle_predictable_angle_localization.RowGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Obl.br3_particle_predictable_angle_localization
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

noncomputable def wideGridMenu (R : ℕ) (X : ℝ) (z : ℂ) : Finset (ℤ × ℤ) :=
  Icc (realGridIndex X z.re - ((R : ℤ) + 1)) (realGridIndex X z.re + ((R : ℤ) + 1)) ×ˢ
    Icc (realGridIndex X z.im - ((R : ℤ) + 1)) (realGridIndex X z.im + ((R : ℤ) + 1))

theorem wideGridMenu_card (R : ℕ) (X : ℝ) (z : ℂ) :
    (wideGridMenu R X z).card = (2 * R + 3) ^ 2 := by
  simp only [wideGridMenu, card_product, Int.card_Icc]
  have hh (q : ℤ) : (q + ((R : ℤ) + 1) + 1 - (q - ((R : ℤ) + 1))).toNat = 2 * R + 3 := by omega
  rw [hh, hh]
  ring

theorem realGridIndex_mem_wide {X x z : ℝ} (hX : 0 < X) (R : ℕ)
    (h : |x - z| ≤ (R : ℝ) * X) :
    realGridIndex X x ∈ Icc (realGridIndex X z - ((R : ℤ) + 1))
      (realGridIndex X z + ((R : ℤ) + 1)) := by
  have hx := realGridIndex_error hX x
  have hz := realGridIndex_error hX z
  have hh := abs_le.mp h
  apply mem_Icc.mpr
  constructor
  · have hc : (realGridIndex X z : ℝ) - ((R : ℝ) + 1) ≤ (realGridIndex X x : ℝ) := by nlinarith
    exact_mod_cast hc
  · have hc : (realGridIndex X x : ℝ) ≤ (realGridIndex X z : ℝ) + ((R : ℝ) + 1) := by nlinarith
    exact_mod_cast hc

theorem gridIndex_mem_wide {X : ℝ} (hX : 0 < X) (R : ℕ) {v z : ℂ}
    (h : ‖v - z‖ ≤ (R : ℝ) * X) : gridIndex X v ∈ wideGridMenu R X z :=
  mem_product.mpr ⟨realGridIndex_mem_wide hX R ((Complex.abs_re_le_norm (v - z)).trans h),
    realGridIndex_mem_wide hX R ((Complex.abs_im_le_norm (v - z)).trans h)⟩

/-- The unscaled anisotropic coordinates have an absolute rectangle
bound, inherited from the accepted normalized-stretch estimate. -/
theorem stretch_rectangle_norm_le {s X Y : ℝ} {Q R v z : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1)
    (hangle : |(R * star Q).im| ≤ 48 * s) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ X * s) (hv : InRectangle v z R X Y) :
    ‖stretch s Q 0 v - stretch s Q 0 z‖ ≤ 128 * X := by
  have hh := scaledStretch_rectangle_norm_le hs hs1 hQ hR hangle hX hY hYX hv
  have hn : (128 : ℝ)⁻¹ * ‖stretch s Q 0 v - stretch s Q 0 z‖ ≤ X := by
    simpa only [scaledStretch, rescale, sub_zero, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (128 : ℝ)⁻¹)] using hh
  nlinarith

noncomputable def anisotropicCell (s X P c₀ : ℝ) (Q V A : ℂ) : CoarseCell :=
  (gridIndex X (stretch s Q 0 V), gridIndex (X * P) (stretch s Q 0 (A + c₀ • V)))

noncomputable def anisotropicCellMenu (s X P c c₀ : ℝ) (Q z w : ℂ) : Finset CoarseCell :=
  wideGridMenu 256 X (stretch s Q 0 z) ×ˢ
    wideGridMenu 256 (X * P) (stretch s Q 0 (w + (c₀ - c) • z))

theorem anisotropicCellMenu_card (s X P c c₀ : ℝ) (Q z w : ℂ) :
    (anisotropicCellMenu s X P c c₀ Q z w).card = 515 ^ 4 := by
  simp only [anisotropicCellMenu, card_product, wideGridMenu_card]
  norm_num

/-- The final aperture determines the earlier anisotropic cells up to an
absolute finite list. Both columns use exactly the same stretched frame. -/
theorem anisotropicCell_mem_menu {s X Y P U c c₀ : ℝ} {Q V A z w R : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hX : 0 < X) (hP : 0 < P)
    (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1) (hangle : |(R * star Q).im| ≤ 48 * s)
    (hYX : Y ≤ X * s) (hUP : U ≤ P) (hshift : |c₀ - c| ≤ P)
    (hv : InRectangle V z R X Y)
    (hx : InRectangle (A + c • V) w R (X * U) (Y * U)) :
    anisotropicCell s X P c₀ Q V A ∈ anisotropicCellMenu s X P c c₀ Q z w := by
  have hY : 0 ≤ Y := (abs_nonneg _).trans hv.2
  have hx' : InRectangle (A + c • V) w R (X * P) (Y * P) :=
    ⟨hx.1.trans (mul_le_mul_of_nonneg_left hUP hX.le),
      hx.2.trans (mul_le_mul_of_nonneg_left hUP hY)⟩
  have hmove := rectangle_shift_time hshift hv hx'
  have hvn := stretch_rectangle_norm_le hs hs1 hQ hR hangle hX.le hY hYX hv
  have hxn := stretch_rectangle_norm_le hs hs1 hQ hR hangle
    (show 0 ≤ 2 * (X * P) by positivity) (show 0 ≤ 2 * (Y * P) by positivity)
    (show 2 * (Y * P) ≤ 2 * (X * P) * s by nlinarith [mul_le_mul_of_nonneg_right hYX hP.le]) hmove
  exact mem_product.mpr ⟨gridIndex_mem_wide hX 256 (by norm_num; linarith),
    gridIndex_mem_wide (mul_pos hX hP) 256 (hxn.trans_eq (by norm_num; ring))⟩

/-- Pull an actual Cartesian origin in stretched coordinates back to the
original frame. No enlargement is used for this coarse aperture. -/
noncomputable def anisotropicCellOrigin (s X : ℝ) (Q : ℂ) (q : ℤ × ℤ) : ℂ :=
  compress s (gridOrigin X q) / Q

theorem anisotropicCellOrigin_mul {s X : ℝ} {Q : ℂ} (hQ : Q ≠ 0) (q : ℤ × ℤ) :
    anisotropicCellOrigin s X Q q * Q = compress s (gridOrigin X q) := div_mul_cancel₀ _ hQ

theorem stretch_anisotropicCellOrigin {s X : ℝ} {Q : ℂ}
    (hs : 0 < s) (hQ : Q ≠ 0) (q : ℤ × ℤ) :
    stretch s Q 0 (anisotropicCellOrigin s X Q q) = gridOrigin X q := by
  rw [stretch, sub_zero, anisotropicCellOrigin_mul hQ, compress_comp, inv_mul_cancel₀ hs.ne', compress_one]

theorem anisotropicCell_local_identity {s X : ℝ} {Q v : ℂ}
    (hs : 0 < s) (hQ : Q ≠ 0) :
    stretch s Q (anisotropicCellOrigin s X Q (gridIndex X (stretch s Q 0 v))) v =
      stretch s Q 0 v - gridOrigin X (gridIndex X (stretch s Q 0 v)) := by
  rw [← stretch_anisotropicCellOrigin hs hQ]
  exact (stretch_sub s Q 0 v _).symm

theorem anisotropicCell_local_norm {s X : ℝ} {Q v : ℂ}
    (hs : 0 < s) (hX : 0 < X) (hQ : Q ≠ 0) :
    ‖X⁻¹ • stretch s Q (anisotropicCellOrigin s X Q (gridIndex X (stretch s Q 0 v))) v‖ ≤ 2 := by
  rw [anisotropicCell_local_identity hs hQ]
  exact grid_rescale_norm hX (stretch s Q 0 v)

/-- The actual coarse cell has exact physical widths X and X*s. -/
theorem anisotropicCell_rectangle {s X : ℝ} {Q v : ℂ}
    (hs : 0 < s) (hX : 0 < X) (hQ : Q ≠ 0) :
    InRectangle v (anisotropicCellOrigin s X Q (gridIndex X (stretch s Q 0 v))) Q X (X * s) := by
  let z := stretch s Q 0 v
  have hre := realGridIndex_error hX z.re
  have him := realGridIndex_error hX z.im
  have heq : (v - anisotropicCellOrigin s X Q (gridIndex X z)) * Q =
      compress s (z - gridOrigin X (gridIndex X z)) := by
    rw [compress_sub, compress_stretch hs.ne', sub_zero, sub_mul, anisotropicCellOrigin_mul hQ]
  unfold InRectangle
  rw [heq]
  constructor
  · simpa only [compress, Complex.sub_re, gridOrigin, gridIndex, Complex.smul_re,
      smul_eq_mul, abs_of_nonneg hre.1] using hre.2.le
  · have hh : |(z - gridOrigin X (gridIndex X z)).im| ≤ X := by
      simpa only [Complex.sub_im, gridOrigin, gridIndex, Complex.smul_im,
        smul_eq_mul, abs_of_nonneg him.1] using him.2.le
    simp only [compress, abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left hh hs.le).trans_eq (mul_comm _ _)

end Submission.Obl.br3_selected_profile_affine_block_laws
