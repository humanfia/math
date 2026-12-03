/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/AngleGrid.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.Normalization

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Finset Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
  (gridIndex gridMenu gridMenu_card gridIndex_mem_menu)
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
  (realGridIndex_error)

theorem norm_sub_le_of_gridIndex_eq {s : ℝ} {z w : ℂ} (hs : 0 < s)
    (hgrid : gridIndex s z = gridIndex s w) : ‖z - w‖ ≤ 2 * s := by
  have hzre := realGridIndex_error hs z.re
  have hwre := realGridIndex_error hs w.re
  have hzim := realGridIndex_error hs z.im
  have hwim := realGridIndex_error hs w.im
  have hre := congrArg Prod.fst hgrid
  have him := congrArg Prod.snd hgrid
  simp only [gridIndex] at hre him
  rw [hre] at hzre
  rw [him] at hzim
  have hreal : |z.re - w.re| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
  have himag : |z.im - w.im| ≤ s := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * s := by
      simp only [Complex.sub_re, Complex.sub_im]
      linarith only [hreal, himag]

theorem unit_close_to_sign {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ≤ 2 * |z.im| ∨ ‖z + 1‖ ≤ 2 * |z.im| := by
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
  have hn : 1 ≤ |z.re| + |z.im| := hz ▸ Complex.norm_le_abs_re_add_abs_im z
  by_cases hp : 0 ≤ z.re
  · left
    rw [abs_of_nonneg hp] at hn
    have hsub : z.re - 1 ≤ 0 := by linarith only [(abs_le.mp hre).2]
    calc
      ‖z - 1‖ ≤ |z.re - 1| + |z.im| := by
        simpa only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          sub_zero] using Complex.norm_le_abs_re_add_abs_im (z - 1)
      _ ≤ 2 * |z.im| := by rw [abs_of_nonpos hsub]; linarith only [hn]
  · right
    rw [abs_of_nonpos (le_of_not_ge hp)] at hn
    have hadd : 0 ≤ z.re + 1 := by linarith only [(abs_le.mp hre).1]
    calc
      ‖z + 1‖ ≤ |z.re + 1| + |z.im| := by
        simpa only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
          add_zero] using Complex.norm_le_abs_re_add_abs_im (z + 1)
      _ ≤ 2 * |z.im| := by rw [abs_of_nonneg hadd]; linarith only [hn]

theorem projective_close_or_neg {r u : ℂ} {s : ℝ}
    (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hsin : |(r * star u).im| ≤ 16 * s) :
    ‖u - r‖ ≤ 32 * s ∨ ‖u - -r‖ ≤ 32 * s := by
  have hunit : ‖u * star r‖ = 1 := by simp [norm_mul, hr, hu]
  have hcross : (u * star r).im = -(r * star u).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsin' : |(u * star r).im| ≤ 16 * s := by rwa [hcross, abs_neg]
  have hrr : r * star r = 1 := by rw [Complex.star_def, Complex.mul_conj', hr]; norm_num
  have hsub : ‖u - r‖ = ‖u * star r - 1‖ := by
    calc
      ‖u - r‖ = ‖(u - r) * star r‖ := by simp [norm_mul, hr]
      _ = _ := by rw [sub_mul, hrr]
  have hadd : ‖u - -r‖ = ‖u * star r + 1‖ := by
    calc
      ‖u - -r‖ = ‖(u + r) * star r‖ := by simp [norm_mul, hr]
      _ = _ := by rw [add_mul, hrr]
  rcases unit_close_to_sign hunit with h | h
  · left; rw [hsub]; linarith only [h, hsin']
  · right; rw [hadd]; linarith only [h, hsin']

noncomputable def angleFrame {n : ℕ} (s : ℝ) (θ : Fin n → ℂ) (x : ℤ × ℤ) : ℂ :=
  if hx : ∃ i, gridIndex (16 * s) (θ i) = x then θ (Classical.choose hx) else 1

theorem angleFrame_norm {n : ℕ} (s : ℝ) (θ : Fin n → ℂ)
    (hθ : ∀ i, ‖θ i‖ = 1) (x : ℤ × ℤ) : ‖angleFrame s θ x‖ = 1 := by
  classical
  unfold angleFrame
  split_ifs with hx
  · exact hθ _
  · simp

theorem angleFrame_close {n : ℕ} {s : ℝ} (hs : 0 < s)
    (θ : Fin n → ℂ) (i : Fin n) :
    ‖angleFrame s θ (gridIndex (16 * s) (θ i)) - θ i‖ ≤ 32 * s := by
  classical
  have hx : ∃ k, gridIndex (16 * s) (θ k) = gridIndex (16 * s) (θ i) := ⟨i, rfl⟩
  unfold angleFrame
  rw [dif_pos hx]
  have hh := norm_sub_le_of_gridIndex_eq (by positivity : 0 < 16 * s)
    (Classical.choose_spec hx)
  convert hh using 1 <;> ring

theorem angleFrame_sine {r u Q : ℂ} {s : ℝ} (hr : ‖r‖ = 1)
    (hsin : |(r * star u).im| ≤ 16 * s) (hQu : ‖Q - u‖ ≤ 32 * s) :
    |(r * star Q).im| ≤ 48 * s := by
  have heq : (r * star Q).im = (r * star u).im + (r * star (Q - u)).im := by
    simp only [star_sub, mul_sub, Complex.sub_im]
    ring
  have herr : |(r * star (Q - u)).im| ≤ ‖Q - u‖ := by
    calc
      _ ≤ ‖r * star (Q - u)‖ := Complex.abs_im_le_norm _
      _ = ‖Q - u‖ := by rw [norm_mul, norm_star, hr, one_mul]
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith only [hsin, herr, hQu])

noncomputable def angleMenu (s : ℝ) (r : ℂ) : Finset (ℤ × ℤ) :=
  gridMenu (16 * s) r ∪ gridMenu (16 * s) (-r)

theorem angleMenu_nonempty (s : ℝ) (r : ℂ) : (angleMenu s r).Nonempty := by
  have hh : (gridMenu (16 * s) r).Nonempty := card_pos.mp (by rw [gridMenu_card]; norm_num)
  exact hh.mono subset_union_left

theorem angleMenu_card (s : ℝ) (r : ℂ) : (angleMenu s r).card ≤ 242 := by
  have hh := card_union_le (gridMenu (16 * s) r) (gridMenu (16 * s) (-r))
  simpa only [angleMenu, gridMenu_card] using hh

theorem gridIndex_mem_angleMenu {s : ℝ} {r u : ℂ} (hs : 0 < s)
    (hr : ‖r‖ = 1) (hu : ‖u‖ = 1) (hsin : |(r * star u).im| ≤ 16 * s) :
    gridIndex (16 * s) u ∈ angleMenu s r := by
  rcases projective_close_or_neg hr hu hsin with h | h
  · apply mem_union_left
    exact gridIndex_mem_menu (by positivity) (h.trans (by linarith only [hs]))
  · apply mem_union_right
    exact gridIndex_mem_menu (by positivity) (h.trans (by linarith only [hs]))

end Submission.Obl.br3_particle_predictable_angle_localization
