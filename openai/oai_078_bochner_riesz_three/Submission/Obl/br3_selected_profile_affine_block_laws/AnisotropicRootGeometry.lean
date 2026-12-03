/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicRootGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicRootGeometry.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_particle_predictable_angle_localization.CapPullback
import Submission.Obl.br3_particle_predictable_angle_localization.StretchGeometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Lib.BR3Transport
open Submission.Obl.br3_particle_predictable_angle_localization

/-- Local coordinates in a cap of tangential width `s` and normal width `s*d`. -/
noncomputable def anisotropicCoordinates (s d : ℝ) (Q o v : ℂ) : ℂ :=
  s⁻¹ • stretch d Q o v

/-- The original center corresponding to a local cap center. -/
noncomputable def anisotropicCenter (s d : ℝ) (Q o Z : ℂ) : ℂ :=
  o + s • (compress d Z / Q)

lemma anisotropicCoordinates_scaled (s t d : ℝ) (Q o v : ℂ) :
    anisotropicCoordinates s d Q (t⁻¹ • o) (t⁻¹ • v) =
      anisotropicCoordinates (s * t) d Q o v := by
  simp only [anisotropicCoordinates, stretch, ← smul_sub, smul_mul_assoc,
    compress_smul, smul_smul, mul_inv_rev]
  rw [mul_comm s⁻¹ t⁻¹]

/-- Scaling the current position by the coarse time width is exactly the
two-scale physical normalization, with no adjustment of the observed time. -/
lemma anisotropicCoordinates_scaled_rpow {ρ : ℝ} (hρ : 0 < ρ)
    (b r d : ℝ) (Q o v : ℂ) :
    anisotropicCoordinates (ρ ^ b) d Q ((ρ ^ r)⁻¹ • o) ((ρ ^ r)⁻¹ • v) =
      anisotropicCoordinates (ρ ^ (b + r)) d Q o v := by
  rw [anisotropicCoordinates_scaled, Real.rpow_add hρ]

lemma anisotropicCoordinates_sub {s d : ℝ} (hs : s ≠ 0) (hd : d ≠ 0)
    {Q : ℂ} (hQ : Q ≠ 0) (o v Z : ℂ) :
    compress d (anisotropicCoordinates s d Q o v - Z) =
      s⁻¹ • ((v - anisotropicCenter s d Q o Z) * Q) := by
  rw [anisotropicCoordinates, compress_sub, compress_smul, compress_stretch hd]
  simp only [anisotropicCenter, sub_add_eq_sub_sub, sub_mul, smul_sub,
    smul_mul_assoc, smul_smul, inv_mul_cancel₀ hs, one_smul, div_mul_cancel₀ _ hQ]

lemma anisotropicCoordinates_rectangle {s d B A B' A' : ℝ} {Q R R' : ℂ}
    (hs : 0 < s) (hd : d ≠ 0) (hQ : Q ≠ 0)
    (hrect : ∀ z : ℂ, InRectangle z 0 R B A →
      InRectangle (compress d z) 0 R' B' A') (o v Z : ℂ)
    (hv : InRectangle (anisotropicCoordinates s d Q o v) Z R B A) :
    InRectangle v (anisotropicCenter s d Q o Z) (Q * R') (s * B') (s * A') := by
  have hh := hrect (anisotropicCoordinates s d Q o v - Z)
    (by simpa only [InRectangle, sub_zero] using hv)
  rw [anisotropicCoordinates_sub hs.ne' hd hQ] at hh
  simp only [InRectangle, sub_zero, smul_mul_assoc, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs),
    mul_assoc] at hh ⊢
  exact ⟨(inv_mul_le_iff₀ hs).mp hh.1, (inv_mul_le_iff₀ hs).mp hh.2⟩

/-- A local root rectangle pulls back to an earlier-time aperture. The
same depths and frame work for both columns and every choice of centers.
The accepted compression geometry gives the exact weighted depth gain. -/
theorem anisotropic_root_geometry {ρ γ b d r B A : ℝ} {Q R : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hd : 0 ≤ d)
    (hBA : B ≤ A) (hQ : ‖Q‖ = 1) (hR : ‖R‖ = 1) :
    ∃ B' A' : ℝ, ∃ R' : ℂ,
      b + B ≤ B' ∧ B' ≤ A' ∧ A' ≤ b + A + d ∧
      B' + A' = 2 * b + B + A + d ∧ ‖R'‖ = 1 ∧
      apertureWeight γ b (b + d) + apertureWeight γ B A ≤ apertureWeight γ B' A' ∧
      ∀ V X v₀ x₀ Z W : ℂ,
        InRectangle (anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ V) Z R (ρ ^ B) (ρ ^ A) →
        InRectangle (anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q x₀ X) W R (ρ ^ B) (ρ ^ A) →
        InRectangle V (anisotropicCenter (ρ ^ b) (ρ ^ d) Q v₀ Z) R'
          (2 * ρ ^ B') (2 * ρ ^ A') ∧
        InRectangle X (anisotropicCenter (ρ ^ (b + r)) (ρ ^ d) Q x₀ W) R'
          (2 * ρ ^ (B' + r)) (2 * ρ ^ (A' + r)) := by
  obtain ⟨B₀, A₀, R₀, hBB, hBA₀, hAA, hsum, hR₀, hrect⟩ :=
    compress_rectangle_depths hρ hρ1 hd hBA hR
  have hQ0 : Q ≠ 0 := by intro hh; simp [hh] at hQ
  have hweight := compressed_weight_le hγ hBB hsum
  refine ⟨b + B₀, b + A₀, Q * R₀, by linarith, by linarith, by linarith,
    by linarith, by simp [hQ, hR₀], ?_, ?_⟩
  · unfold apertureWeight at hweight ⊢
    linarith
  · intro V X v₀ x₀ Z W hV hX
    have hv := anisotropicCoordinates_rectangle (Real.rpow_pos_of_pos hρ b)
      (Real.rpow_pos_of_pos hρ d).ne' hQ0 hrect v₀ V Z hV
    have hx := anisotropicCoordinates_rectangle (Real.rpow_pos_of_pos hρ (b + r))
      (Real.rpow_pos_of_pos hρ d).ne' hQ0 hrect x₀ X W hX
    have hscale (t u : ℝ) : ρ ^ t * (2 * ρ ^ u) = 2 * ρ ^ (t + u) := by
      rw [Real.rpow_add hρ]
      ring
    simp_rw [hscale] at hv hx
    refine ⟨hv, ?_⟩
    have hswap (u : ℝ) : (b + r) + u = (b + u) + r := by ring
    simpa only [hswap] using hx

end Submission.Obl.br3_selected_profile_affine_block_laws
