import Submission.Lib.BR3Transport
import Submission.Lib.BR3ScalarExpansion.Part0

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- Simultaneous translation and isotropic rescaling of particle coordinates. -/
noncomputable def rescale (s : ℝ) (o v : ℂ) : ℂ := s⁻¹ • (v - o)

theorem rescale_sub_mul (s : ℝ) (o v z r : ℂ) :
    (rescale s o v - rescale s o z) * r = s⁻¹ • ((v - z) * r) := by
  simp only [rescale, Complex.real_smul]
  ring

theorem rectangle_rescale_iff {s : ℝ} (hs : 0 < s) (o v z r : ℂ) (B A : ℝ) :
    InRectangle (rescale s o v) (rescale s o z) r B A ↔
      InRectangle v z r (s * B) (s * A) := by
  simp only [InRectangle, rescale_sub_mul, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  constructor
  · rintro ⟨hB, hA⟩
    exact ⟨(inv_mul_le_iff₀ hs).mp hB, (inv_mul_le_iff₀ hs).mp hA⟩
  · rintro ⟨hB, hA⟩
    exact ⟨(inv_mul_le_iff₀ hs).mpr hB, (inv_mul_le_iff₀ hs).mpr hA⟩

theorem rescale_transport (s c : ℝ) (v₀ a₀ V A w : ℂ) :
    rescale s a₀ A + c • rescale s v₀ V - rescale s (a₀ + c • v₀) w =
      s⁻¹ • (A + c • V - w) := by
  simp only [rescale, Complex.real_smul]
  ring

theorem rectangle_rescale_transport_iff {s : ℝ} (hs : 0 < s)
    (c : ℝ) (v₀ a₀ V A w r : ℂ) (B F : ℝ) :
    InRectangle (rescale s a₀ A + c • rescale s v₀ V)
      (rescale s (a₀ + c • v₀) w) r B F ↔
      InRectangle (A + c • V) w r (s * B) (s * F) := by
  unfold InRectangle
  rw [rescale_transport]
  simp only [smul_mul_assoc, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hs)]
  exact and_congr (inv_mul_le_iff₀ hs) (inv_mul_le_iff₀ hs)

/-- Two Cartesian grid coordinates of a complex point. -/
noncomputable def gridIndex (s : ℝ) (v : ℂ) : ℤ × ℤ :=
  (realGridIndex s v.re, realGridIndex s v.im)

/-- The corner belonging to a pair of grid coordinates. -/
noncomputable def gridOrigin (s : ℝ) (d : ℤ × ℤ) : ℂ := s • Complex.mk (d.1 : ℝ) (d.2 : ℝ)

theorem grid_rescale_norm {s : ℝ} (hs : 0 < s) (v : ℂ) :
    ‖rescale s (gridOrigin s (gridIndex s v)) v‖ ≤ 2 := by
  have hre := realGridIndex_error hs v.re
  have him := realGridIndex_error hs v.im
  have hr : |(rescale s (gridOrigin s (gridIndex s v)) v).re| ≤ 1 := by
    simp only [rescale, gridOrigin, gridIndex, Complex.smul_re, Complex.sub_re,
      smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg hre.1]
    exact (inv_mul_le_iff₀ hs).mpr (by linarith [hre.2])
  have hi : |(rescale s (gridOrigin s (gridIndex s v)) v).im| ≤ 1 := by
    simp only [rescale, gridOrigin, gridIndex, Complex.smul_im, Complex.sub_im,
      smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg him.1]
    exact (inv_mul_le_iff₀ hs).mpr (by linarith [him.2])
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- A rectangle with a unit frame is in an isotropic ball with the sum of its widths. -/
theorem rectangle_norm_le {v z r : ℂ} {B A : ℝ} (hr : ‖r‖ = 1)
    (h : InRectangle v z r B A) : ‖v - z‖ ≤ B + A := by
  calc
    ‖v - z‖ = ‖(v - z) * r‖ := by rw [norm_mul, hr, mul_one]
    _ ≤ |((v - z) * r).re| + |((v - z) * r).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ B + A := add_le_add h.1 h.2

/-- A bounded real displacement meets a fixed number of grid intervals. -/
theorem gridIndex_mem_Icc {s x z : ℝ} (hs : 0 < s) (h : |x - z| ≤ 4 * s) :
    realGridIndex s x ∈ Icc (realGridIndex s z - 5) (realGridIndex s z + 5) := by
  have hx := realGridIndex_error hs x
  have hz := realGridIndex_error hs z
  have hh := abs_le.mp h
  apply mem_Icc.mpr
  constructor
  · have hc : (realGridIndex s z : ℝ) - 5 ≤ (realGridIndex s x : ℝ) := by
      nlinarith
    exact_mod_cast hc
  · have hc : (realGridIndex s x : ℝ) ≤ (realGridIndex s z : ℝ) + 5 := by
      nlinarith
    exact_mod_cast hc

/-- The finite menu of grid cells near a specified center. -/
noncomputable def gridMenu (s : ℝ) (v : ℂ) : Finset (ℤ × ℤ) :=
  Icc (realGridIndex s v.re - 5) (realGridIndex s v.re + 5) ×ˢ
    Icc (realGridIndex s v.im - 5) (realGridIndex s v.im + 5)

theorem gridMenu_card (s : ℝ) (v : ℂ) : (gridMenu s v).card = 121 := by
  simp only [gridMenu, card_product, Int.card_Icc]
  have h (z : ℤ) : (z + 5 + 1 - (z - 5)).toNat = 11 := by omega
  rw [h, h]

theorem gridIndex_mem_menu {s : ℝ} (hs : 0 < s) {v z : ℂ}
    (h : ‖v - z‖ ≤ 4 * s) : gridIndex s v ∈ gridMenu s z := by
  apply mem_product.mpr
  exact ⟨gridIndex_mem_Icc hs ((Complex.abs_re_le_norm (v - z)).trans h),
    gridIndex_mem_Icc hs ((Complex.abs_im_le_norm (v - z)).trans h)⟩

/-- The velocity and intercept grid cells determined by a transport column
belong to a menu of absolute size, independent of the particle population. -/
theorem transport_grid_menu {e t B A c : ℝ} {V A₀ z w r : ℂ}
    (he : 0 < e) (he1 : e ≤ 1) (ht : 0 ≤ t) (hBA : B ≤ A)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ = 1)
    (hv : InRectangle V z r (e ^ B) (e ^ A))
    (hp : InRectangle (A₀ + c • V) w r (e ^ (B + t)) (e ^ (A + t))) :
    (gridIndex (e ^ B) V, gridIndex (e ^ B) A₀) ∈
      gridMenu (e ^ B) z ×ˢ gridMenu (e ^ B) (w - c • z) := by
  have hAB : e ^ A ≤ e ^ B := Real.rpow_le_rpow_of_exponent_ge he he1 hBA
  have hB : 0 ≤ e ^ B := (Real.rpow_pos_of_pos he B).le
  have hvel := rectangle_norm_le hr hv
  have hpos := transport_rectangle_to_root hc (Real.rpow_le_one he.le he1 ht) hv
    (by simpa only [Real.rpow_add he] using hp)
  have hint := rectangle_norm_le hr hpos
  exact mem_product.mpr ⟨gridIndex_mem_menu (Real.rpow_pos_of_pos he B) (by linarith),
    gridIndex_mem_menu (Real.rpow_pos_of_pos he B) (by linarith)⟩

end Submission.Obl.br3_fixed_shape_cap_standardization
