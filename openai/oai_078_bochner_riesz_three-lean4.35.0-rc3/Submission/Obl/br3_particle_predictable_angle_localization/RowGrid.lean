/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/RowGrid.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.AngleGrid

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Finset Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
  (rescale gridIndex gridMenu gridMenu_card gridIndex_mem_menu)

/-- The global stretched coordinates, divided by an absolute constant. -/
noncomputable def scaledStretch (s : ℝ) (Q v : ℂ) : ℂ :=
  rescale 128 0 (stretch s Q 0 v)

theorem scaledStretch_sub (s : ℝ) (Q v z : ℂ) :
    scaledStretch s Q v - scaledStretch s Q z =
      rescale 128 0 (compress s⁻¹ ((v - z) * Q)) := by
  simp only [scaledStretch, rescale, sub_zero, ← smul_sub, stretch_sub]

/-- A compatible root rectangle meets a bounded number of the normalized
Cartesian cells in a nearby coarse frame. -/
theorem scaledStretch_rectangle_norm_le {s X Y : ℝ} {Q r v z : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hQ : ‖Q‖ = 1) (hr : ‖r‖ = 1)
    (hangle : |(r * star Q).im| ≤ 48 * s)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X * s)
    (hv : InRectangle v z r X Y) :
    ‖scaledStretch s Q v - scaledStretch s Q z‖ ≤ X := by
  let t := Q * star r
  have ht : ‖t‖ = 1 := by simp [t, hr, hQ]
  have hcross : t.im = -(r * star Q).im := by
    simp only [t, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsin : |t.im| ≤ 48 * s := by rwa [hcross, abs_neg]
  have hrot := rotated_rectangle_bounds ((Complex.abs_re_le_norm t).trans_eq ht)
    ((Complex.abs_im_le_norm t).trans_eq ht) hsin hv.1 hv.2
  have hrr : r * star r = 1 := by rw [Complex.star_def, Complex.mul_conj', hr]; norm_num
  have heq : ((v - z) * r) * t = (v - z) * Q := by
    calc
      _ = (v - z) * Q * (r * star r) := by dsimp only [t]; ring
      _ = _ := by rw [hrr, mul_one]
  rw [heq] at hrot
  have hYX' : Y ≤ X := hYX.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs1 hX])
  have hre : |((v - z) * Q).re| ≤ 2 * X := hrot.1.trans (by linarith only [hYX'])
  have him : |((v - z) * Q).im| ≤ (49 * X) * s :=
    hrot.2.trans (by nlinarith only [hYX])
  have him' : s⁻¹ * |((v - z) * Q).im| ≤ 49 * X :=
    (inv_mul_le_iff₀ hs).mpr (by nlinarith only [him])
  have hnorm : ‖compress s⁻¹ ((v - z) * Q)‖ ≤ 51 * X := by
    calc
      _ ≤ |(compress s⁻¹ ((v - z) * Q)).re| + |(compress s⁻¹ ((v - z) * Q)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |((v - z) * Q).re| + s⁻¹ * |((v - z) * Q).im| := by
        simp [abs_mul, abs_of_pos hs]
      _ ≤ 51 * X := by linarith only [hre, him']
  rw [scaledStretch_sub]
  calc
    ‖rescale 128 0 (compress s⁻¹ ((v - z) * Q))‖ =
        (128 : ℝ)⁻¹ * ‖compress s⁻¹ ((v - z) * Q)‖ := by
      simp [rescale, norm_smul]
    _ ≤ (128 : ℝ)⁻¹ * (51 * X) := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ X := by norm_num; linarith only [hX]

theorem transport_scaledStretch_menu {ρ s a c : ℝ} {Q V A₀ z w r : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hQ : ‖Q‖ = 1) (hr : ‖r‖ = 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hangle : |(r * star Q).im| ≤ 48 * s) (has : ρ ^ a ≤ s)
    (hv : InRectangle V z r 1 (ρ ^ a))
    (hp : InRectangle (A₀ + c • V) w r ρ (ρ ^ (a + 1))) :
    (gridIndex 1 (scaledStretch s Q V), gridIndex 1 (scaledStretch s Q A₀)) ∈
      gridMenu 1 (scaledStretch s Q z) ×ˢ gridMenu 1 (scaledStretch s Q (w - c • z)) := by
  have hy : 0 ≤ ρ ^ a := (Real.rpow_pos_of_pos hρ a).le
  have hroot := transport_rectangle_to_root hc hρ1 hv
    (by simpa only [one_mul, Real.rpow_add hρ, Real.rpow_one] using hp)
  have hvel := scaledStretch_rectangle_norm_le hs hs1 hQ hr hangle
    (X := 1) zero_le_one hy (by simpa using has) hv
  have hpos := scaledStretch_rectangle_norm_le hs hs1 hQ hr hangle
    (X := 2) (Y := 2 * ρ ^ a) (by norm_num) (by positivity)
    (by nlinarith only [has]) (by simpa only [mul_one] using hroot)
  exact mem_product.mpr ⟨gridIndex_mem_menu zero_lt_one (hvel.trans (by norm_num)),
    gridIndex_mem_menu zero_lt_one (hpos.trans (by norm_num))⟩

abbrev RowCell := (ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ))

noncomputable def rowCell {n : ℕ} (s : ℝ) (θ V A₀ : Fin n → ℂ) (i : Fin n) : RowCell :=
  let x := gridIndex (16 * s) (θ i)
  let Q := angleFrame s θ x
  (x, (gridIndex 1 (scaledStretch s Q (V i)), gridIndex 1 (scaledStretch s Q (A₀ i))))

noncomputable def rowMenu {n : ℕ} (s : ℝ) (θ : Fin n → ℂ) (r Z W : ℂ) : Finset RowCell :=
  (angleMenu s r).biUnion fun x =>
    ((gridMenu 1 (scaledStretch s (angleFrame s θ x) Z)) ×ˢ
      (gridMenu 1 (scaledStretch s (angleFrame s θ x) W))).image fun yz => (x, yz)

theorem rowMenu_nonempty {n : ℕ} (s : ℝ) (θ : Fin n → ℂ) (r Z W : ℂ) :
    (rowMenu s θ r Z W).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := angleMenu_nonempty s r
  have hV : (gridMenu 1 (scaledStretch s (angleFrame s θ x) Z)).Nonempty :=
    card_pos.mp (by rw [gridMenu_card]; norm_num)
  have hA : (gridMenu 1 (scaledStretch s (angleFrame s θ x) W)).Nonempty :=
    card_pos.mp (by rw [gridMenu_card]; norm_num)
  obtain ⟨v, hv⟩ := hV
  obtain ⟨a, ha⟩ := hA
  exact ⟨(x, (v, a)), mem_biUnion.mpr
    ⟨x, hx, mem_image.mpr ⟨(v, a), mem_product.mpr ⟨hv, ha⟩, rfl⟩⟩⟩

theorem rowMenu_card {n : ℕ} (s : ℝ) (θ : Fin n → ℂ) (r Z W : ℂ) :
    (rowMenu s θ r Z W).card ≤ 3543122 := by
  classical
  calc
    (rowMenu s θ r Z W).card ≤ (angleMenu s r).card * 14641 := by
      apply card_biUnion_le_card_mul
      intro x _
      exact card_image_le.trans (by simp [card_product, gridMenu_card])
    _ ≤ 242 * 14641 := Nat.mul_le_mul_right 14641 (angleMenu_card s r)
    _ = 3543122 := by norm_num

theorem rowCell_mem_menu {n : ℕ} {ρ s a c : ℝ} (θ V A₀ : Fin n → ℂ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1)
    (hθ : ∀ i, ‖θ i‖ = 1) {r z w : ℂ} (hr : ‖r‖ = 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (has : ρ ^ a ≤ s) (i : Fin n)
    (hsin : |(r * star (θ i)).im| ≤ 16 * s)
    (hv : InRectangle (V i) z r 1 (ρ ^ a))
    (hp : InRectangle (A₀ i + c • V i) w r ρ (ρ ^ (a + 1))) :
    rowCell s θ V A₀ i ∈ rowMenu s θ r z (w - c • z) := by
  classical
  have hx := gridIndex_mem_angleMenu hs hr (hθ i) hsin
  have hcoarse := angleFrame_sine hr hsin (angleFrame_close hs θ i)
  have hspace := transport_scaledStretch_menu hρ hρ1 hs hs1
    (angleFrame_norm s θ hθ _) hr hc hcoarse has hv hp
  exact mem_biUnion.mpr ⟨_, hx, mem_image.mpr ⟨_, hspace, rfl⟩⟩

end Submission.Obl.br3_particle_predictable_angle_localization
