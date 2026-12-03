/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicTransportGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicTransportGeometry.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicRootGeometry
import Submission.Obl.br3_particle_predictable_angle_localization.CellGeometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Lib.BR3Transport
open Submission.Obl.br3_particle_predictable_angle_localization
open Submission.Obl.br3_fixed_shape_cap_standardization (rescale rectangle_rescale_iff)

/-- Exact coarse cap compatibility bounds the local phase coordinates,
without dividing them by an additional absolute constant. -/
lemma anisotropicCoordinates_norm_le_two {s d : ℝ} {Q o v : ℂ}
    (hs : 0 < s) (hd : 0 < d) (hv : InRectangle v o Q s (s * d)) :
    ‖anisotropicCoordinates s d Q o v‖ ≤ 2 := by
  have hh : InRectangle (s⁻¹ • (v - o)) 0 Q 1 d := by
    simp only [InRectangle, sub_zero, smul_mul_assoc, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    exact ⟨(inv_mul_le_iff₀ hs).mpr (by simpa only [mul_one] using hv.1),
      (inv_mul_le_iff₀ hs).mpr hv.2⟩
  simpa only [stretch, sub_zero, smul_mul_assoc, compress_smul, anisotropicCoordinates] using
    stretch_norm_le_two hd hh

lemma anisotropicCoordinates_affine (s d c : ℝ) (Q v₀ a₀ V A : ℂ) :
    anisotropicCoordinates s d Q (a₀ + c • v₀) (A + c • V) =
      anisotropicCoordinates s d Q a₀ A + c • anisotropicCoordinates s d Q v₀ V := by
  simp only [anisotropicCoordinates, stretch_affine, smul_add, smul_comm c s⁻¹]

lemma anisotropicCoordinates_scale_outer (s q d : ℝ) (Q o v : ℂ) :
    anisotropicCoordinates (s * q) d Q o v = q⁻¹ • anisotropicCoordinates s d Q o v := by
  simp only [anisotropicCoordinates, mul_inv_rev, smul_smul]

/-- The local trajectory has the actual time difference from the coarse
prefix. Its moving center is determined by that prefix and the fine time. -/
lemma anisotropicCoordinates_trajectory (s q d c₀ c : ℝ) (Q v₀ x₀ V A : ℂ) :
    anisotropicCoordinates (s * q) d Q x₀ (A + c₀ • V) +
        ((c - c₀) / q) • anisotropicCoordinates s d Q v₀ V =
      anisotropicCoordinates (s * q) d Q (x₀ + (c - c₀) • v₀) (A + c • V) := by
  have heq : A + c • V = (A + c₀ • V) + (c - c₀) • V := by
    simp only [sub_smul]
    abel
  rw [heq, anisotropicCoordinates_affine]
  simp only [anisotropicCoordinates_scale_outer, smul_smul, div_eq_mul_inv]

/-- The accepted bounded-angle stretch comparison, with arbitrary base
depth and the exact residual depth `A-b-d`. The factor 128 is absorbed
later by a fixed finite cover, without changing the local coordinates. -/
theorem anisotropic_rectangle_normalization {ρ b d B A : ℝ} {Q R o v z : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hda : B + d ≤ A)
    (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1)
    (hangle : |(R * star Q).im| ≤ 48 * ρ ^ d)
    (hv : InRectangle v z R (ρ ^ B) (ρ ^ A)) :
    InRectangle (anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q o v)
      (anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q o z)
      (stretchedFrame (ρ ^ d) (R * star Q))
      (128 * ρ ^ (B - b)) (128 * ρ ^ (A - b - d)) := by
  have hs := Real.rpow_pos_of_pos hρ d
  have hside : ρ ^ A ≤ ρ ^ B * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hda
  have hh := normalized_stretch_rectangle (o := o) hs (Real.rpow_le_one hρ.le hρ1 hd)
    hQ hR hangle (Real.rpow_pos_of_pos hρ B).le
    (Real.rpow_pos_of_pos hρ A).le hside hv
  have hraw := (rectangle_rescale_iff (s := (128 : ℝ)) (by norm_num) 0
    (stretch (ρ ^ d) Q o v) (stretch (ρ ^ d) Q o z)
    (stretchedFrame (ρ ^ d) (R * star Q)) (ρ ^ B) (ρ ^ A / ρ ^ d)).mp hh
  have hwidth (u : ℝ) : ρ ^ b * (128 * ρ ^ (u - b)) = 128 * ρ ^ u := by
    rw [mul_left_comm, ← Real.rpow_add hρ]
    congr 2
    ring
  have hwidthA : ρ ^ b * (128 * ρ ^ (A - b - d)) = 128 * (ρ ^ A / ρ ^ d) := by
    rw [← Real.rpow_sub hρ, mul_left_comm, ← Real.rpow_add hρ]
    congr 2
    ring
  have hn := (rectangle_rescale_iff (Real.rpow_pos_of_pos hρ b) 0
    (stretch (ρ ^ d) Q o v) (stretch (ρ ^ d) Q o z)
    (stretchedFrame (ρ ^ d) (R * star Q))
      (128 * ρ ^ (B - b)) (128 * ρ ^ (A - b - d))).mpr
    (by simpa only [hwidth, hwidthA] using hraw)
  simpa only [rescale, sub_zero, anisotropicCoordinates] using hn

/-- Normalizing about a coarse aperture produces the residual duration
`t-r` and subtracts exactly `d` from the aspect, in one common frame. -/
theorem anisotropic_transport_normalization {ρ b d B A t r c₀ c : ℝ}
    {Q R v₀ x₀ V A₀ z w : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) (hda : B + d ≤ A)
    (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1)
    (hangle : |(R * star Q).im| ≤ 48 * ρ ^ d)
    (hv : InRectangle V z R (ρ ^ B) (ρ ^ A))
    (hp : InRectangle (A₀ + c • V) w R (ρ ^ (B + t)) (ρ ^ (A + t))) :
    InRectangle (anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ V)
      (anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ z)
      (stretchedFrame (ρ ^ d) (R * star Q))
      (128 * ρ ^ (B - b)) (128 * ρ ^ (A - b - d)) ∧
    InRectangle
      (anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q x₀ (A₀ + c₀ • V) +
        ((c - c₀) / ρ ^ r) • anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ V)
      (anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q (x₀ + (c - c₀) • v₀) w)
      (stretchedFrame (ρ ^ d) (R * star Q))
      (128 * ρ ^ (B - b + (t - r))) (128 * ρ ^ (A - b - d + (t - r))) := by
  refine ⟨anisotropic_rectangle_normalization hρ hρ1 hd hda hQ hR hangle hv, ?_⟩
  have hp' := anisotropic_rectangle_normalization (b := b + r)
    (o := x₀ + (c - c₀) • v₀) hρ hρ1 hd (by linarith) hQ hR hangle hp
  have htraj := anisotropicCoordinates_trajectory (ρ ^ b) (ρ ^ r) (ρ ^ d) c₀ c Q v₀ x₀ V A₀
  rw [← Real.rpow_add hρ] at htraj
  rw [htraj]
  have heq₁ : B + t - (b + r) = B - b + (t - r) := by ring
  have heq₂ : A + t - (b + r) - d = A - b - d + (t - r) := by ring
  simpa only [heq₁, heq₂] using hp'

end Submission.Obl.br3_selected_profile_affine_block_laws
