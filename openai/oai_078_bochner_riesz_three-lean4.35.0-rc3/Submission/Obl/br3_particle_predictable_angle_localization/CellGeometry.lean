/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/CellGeometry.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.RowGrid

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
  (rescale rectangle_rescale_iff gridOrigin gridIndex grid_rescale_norm)

/-- Pull a unit cell's origin back to the original particle coordinates. -/
noncomputable def cellOrigin (s : ℝ) (Q : ℂ) (x : ℤ × ℤ) : ℂ :=
  compress s ((128 : ℝ) • gridOrigin 1 x) / Q

theorem stretch_cellOrigin {s : ℝ} {Q : ℂ} (hs : 0 < s) (hQ : Q ≠ 0)
    (x : ℤ × ℤ) : stretch s Q 0 (cellOrigin s Q x) = (128 : ℝ) • gridOrigin 1 x := by
  simp only [stretch, cellOrigin, sub_zero]
  rw [div_mul_cancel₀ _ hQ, compress_comp, inv_mul_cancel₀ hs.ne', compress_one]

theorem rescale_stretch_cellOrigin {s : ℝ} {Q : ℂ} (hs : 0 < s) (hQ : Q ≠ 0)
    (x : ℤ × ℤ) (v : ℂ) :
    rescale 128 0 (stretch s Q (cellOrigin s Q x) v) =
      rescale 1 (gridOrigin 1 x) (scaledStretch s Q v) := by
  have heq : stretch s Q (cellOrigin s Q x) v =
      stretch s Q 0 v - (128 : ℝ) • gridOrigin 1 x := by
    rw [← stretch_cellOrigin hs hQ x, stretch_sub]
    rfl
  rw [heq]
  simp [scaledStretch, rescale, smul_sub, smul_smul]

theorem normalized_stretch_rectangle {s X Y : ℝ} {Q r o v z : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hQ : ‖Q‖ = 1) (hr : ‖r‖ = 1)
    (hangle : |(r * star Q).im| ≤ 48 * s)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X * s)
    (hv : InRectangle v z r X Y) :
    InRectangle (rescale 128 0 (stretch s Q o v))
      (rescale 128 0 (stretch s Q o z)) (stretchedFrame s (r * star Q)) X (Y / s) := by
  have hrel : ‖r * star Q‖ = 1 := by simp [hQ, hr]
  have hQQ : Q * star Q = 1 := by rw [Complex.star_def, Complex.mul_conj', hQ]; norm_num
  have heq : ((v - z) * Q) * (r * star Q) = (v - z) * r := by
    calc
      _ = (v - z) * r * (Q * star Q) := by ring
      _ = _ := by rw [hQQ, mul_one]
  have hsource : InRectangle ((v - z) * Q) 0 (r * star Q) X Y := by
    simpa only [InRectangle, sub_zero, heq] using hv
  have hb := stretchedFrame_rectangle hs hs1 hrel hangle hX hY hYX hsource
  have hraw : InRectangle (stretch s Q o v) (stretch s Q o z)
      (stretchedFrame s (r * star Q)) (98 * X) (Y / s) := by
    simpa only [InRectangle, stretch_sub, sub_zero, show (2 : ℝ) * (1 + 48) = 98 by norm_num]
      using hb
  apply (rectangle_rescale_iff (s := (128 : ℝ)) (by norm_num) 0
    (stretch s Q o v) (stretch s Q o z) (stretchedFrame s (r * star Q)) X (Y / s)).mpr
  exact ⟨hraw.1.trans (by linarith only [hX]),
    hraw.2.trans (by have hh : 0 ≤ Y / s := div_nonneg hY hs.le; linarith only [hh])⟩

theorem stretch_affine (s c : ℝ) (Q v₀ a₀ V A : ℂ) :
    stretch s Q (a₀ + c • v₀) (A + c • V) =
      stretch s Q a₀ A + c • stretch s Q v₀ V := by
  simp only [stretch]
  rw [← compress_smul, ← compress_add]
  congr 1
  simp only [Complex.real_smul]
  ring

theorem rescale_zero_affine (C c : ℝ) (V A : ℂ) :
    rescale C 0 (A + c • V) = rescale C 0 A + c • rescale C 0 V := by
  simp [rescale, smul_add, smul_smul, mul_comm]
  ring

theorem normalized_stretch_transport {ρ a d c : ℝ} {Q r v₀ a₀ V A₀ z w : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hda : d ≤ a)
    (hQ : ‖Q‖ = 1) (hr : ‖r‖ = 1)
    (hangle : |(r * star Q).im| ≤ 48 * ρ ^ d)
    (hv : InRectangle V z r 1 (ρ ^ a))
    (hp : InRectangle (A₀ + c • V) w r ρ (ρ ^ (a + 1))) :
    InRectangle (rescale 128 0 (stretch (ρ ^ d) Q v₀ V))
      (rescale 128 0 (stretch (ρ ^ d) Q v₀ z))
      (stretchedFrame (ρ ^ d) (r * star Q)) 1 (ρ ^ (a - d)) ∧
    InRectangle (rescale 128 0 (stretch (ρ ^ d) Q a₀ A₀) +
        c • rescale 128 0 (stretch (ρ ^ d) Q v₀ V))
      (rescale 128 0 (stretch (ρ ^ d) Q (a₀ + c • v₀) w))
      (stretchedFrame (ρ ^ d) (r * star Q)) ρ (ρ ^ (a - d + 1)) := by
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hs1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1 hd
  have has : ρ ^ a ≤ ρ ^ d := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hda
  have hvel := normalized_stretch_rectangle (o := v₀) hs hs1 hQ hr hangle zero_le_one
    (Real.rpow_pos_of_pos hρ a).le (by simpa only [one_mul] using has) hv
  have hpos := normalized_stretch_rectangle (o := a₀ + c • v₀)
    hs hs1 hQ hr hangle hρ.le (Real.rpow_pos_of_pos hρ (a + 1)).le
    (by rw [Real.rpow_add hρ, Real.rpow_one]; nlinarith only [mul_le_mul_of_nonneg_left has hρ.le]) hp
  rw [← Real.rpow_sub hρ] at hvel
  have hwidth : ρ ^ (a + 1) / ρ ^ d = ρ ^ (a - d + 1) := by
    rw [← Real.rpow_sub hρ]
    congr 1
    ring
  rw [hwidth, stretch_affine, rescale_zero_affine] at hpos
  exact ⟨hvel, hpos⟩

theorem cell_normalized_norm {n : ℕ} {s : ℝ} (hs : 0 < s)
    (θ V A₀ : Fin n → ℂ) (hθ : ∀ i, ‖θ i‖ = 1) (x : RowCell) (i : Fin n)
    (hi : rowCell s θ V A₀ i = x) :
    ‖rescale 128 0 (stretch s (angleFrame s θ x.1) (cellOrigin s (angleFrame s θ x.1) x.2.1)
      (V i))‖ ≤ 2 ∧
    ‖rescale 128 0 (stretch s (angleFrame s θ x.1) (cellOrigin s (angleFrame s θ x.1) x.2.2)
      (A₀ i))‖ ≤ 2 := by
  have hQ : angleFrame s θ x.1 ≠ 0 := by
    intro hh
    have hnorm := angleFrame_norm s θ hθ x.1
    simp [hh] at hnorm
  rw [rescale_stretch_cellOrigin hs hQ, rescale_stretch_cellOrigin hs hQ]
  have hangle : gridIndex (16 * s) (θ i) = x.1 := congrArg Prod.fst hi
  have hVi : gridIndex 1 (scaledStretch s (angleFrame s θ x.1) (V i)) = x.2.1 := by
    have hh := congrArg (fun y : RowCell => y.2.1) hi
    simpa only [rowCell, hangle] using hh
  have hAi : gridIndex 1 (scaledStretch s (angleFrame s θ x.1) (A₀ i)) = x.2.2 := by
    have hh := congrArg (fun y : RowCell => y.2.2) hi
    simpa only [rowCell, hangle] using hh
  rw [← hVi, ← hAi]
  exact ⟨grid_rescale_norm zero_lt_one _, grid_rescale_norm zero_lt_one _⟩

end Submission.Obl.br3_particle_predictable_angle_localization
