/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicResidualAperture.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicResidualAperture.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
The constructed residual additionally exposes its exact fixed b/a shapes.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicTransportGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureDyadicCover
import Submission.Obl.br3_selected_profile_affine_block_laws.RootSupportCoordinates
import Submission.Lib.BR3PacketAssembly.TransportInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_particle_predictable_angle_localization (stretchedFrame stretchedFrame_norm)

/-- Local coordinates completed by zero on zero-mass particle rows. -/
noncomputable def supportedAnisotropicCoordinates {I : Type*} (μ : I → ℝ)
    (s d : ℝ) (Q o : ℂ) (V : I → ℂ) : I → ℂ := by
  classical
  exact fun i => if 0 < μ i then anisotropicCoordinates s d Q o (V i) else 0

/-- Inside an actual coarse cap, the same finite table gives a bounded
residual line system of aspect `e-d`, duration `t-r`, and the smallest
horizon. Refining by an absolute cover retains its full transport score
apart from the coarse cap weight and `7 * log 16 / ell`. -/
theorem exists_anisotropic_residual_aperture {n m : ℕ} {ρ γ b d e t r c₀ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ)
    (c : Fin m → ℝ) (R z w : Fin m → ℂ) (Q v₀ x₀ : ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hQ : ‖Q‖ = 1) (hR : ∀ j, ‖R j‖ = 1)
    (htime : ∀ j, 0 ≤ c j - c₀ ∧ c j - c₀ ≤ ρ ^ r)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hangle : ∀ j, |(R j * star Q).im| ≤ 48 * ρ ^ d)
    (hcoarse : ∀ i, 0 < μ i →
      InRectangle (V i) v₀ Q (ρ ^ b) (ρ ^ (b + d)) ∧
      InRectangle (A₀ i + c₀ • V i) x₀ Q (ρ ^ (b + r)) (ρ ^ (b + d + r)))
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (R j) (ρ ^ b) (ρ ^ (b + e)) ∧
      InRectangle (A₀ i + c j • V i) (w j) (R j) (ρ ^ (b + t)) (ρ ^ (b + e + t))) :
    ∃ F : ApertureData ρ (t - r) (e - d + (t - r)),
      F.n = n ∧ HEq F.μ μ ∧
      HEq F.V (supportedAnisotropicCoordinates μ (ρ ^ b) (ρ ^ d) Q v₀ V) ∧
      HEq F.A₀ (supportedAnisotropicCoordinates μ (ρ ^ (b + r)) (ρ ^ d) Q x₀
        (fun i => A₀ i + c₀ • V i)) ∧
      (∀ j, F.b j = 0) ∧ (∀ j, F.a j = e - d) ∧
      transportScore ρ (fun _ => apertureWeight γ b (b + e)) p μ c ≤
        apertureWeight γ b (b + d) + F.score γ + 7 * Real.log 16 / Real.log (1 / ρ) := by
  classical
  let V' := supportedAnisotropicCoordinates μ (ρ ^ b) (ρ ^ d) Q v₀ V
  let A' := supportedAnisotropicCoordinates μ (ρ ^ (b + r)) (ρ ^ d) Q x₀
    (fun i => A₀ i + c₀ • V i)
  let c' (j : Fin m) := (c j - c₀) / ρ ^ r
  let R' (j : Fin m) := stretchedFrame (ρ ^ d) (R j * star Q)
  let z' (j : Fin m) := anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ (z j)
  let w' (j : Fin m) := anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q
    (x₀ + (c j - c₀) • v₀) (w j)
  have hnorm (i : Fin n) : ‖V' i‖ ≤ 2 ∧ ‖A' i‖ ≤ 2 := by
    by_cases hi : 0 < μ i
    · have hv := anisotropicCoordinates_norm_le_two (Real.rpow_pos_of_pos hρ b)
        (Real.rpow_pos_of_pos hρ d)
        (by simpa only [Real.rpow_add hρ] using (hcoarse i hi).1)
      have ha := anisotropicCoordinates_norm_le_two (Real.rpow_pos_of_pos hρ (b + r))
        (Real.rpow_pos_of_pos hρ d)
        (by simpa only [Real.rpow_add hρ, mul_assoc, mul_left_comm, mul_comm] using (hcoarse i hi).2)
      simpa only [V', A', supportedAnisotropicCoordinates, ite_eq_left hi] using And.intro hv ha
    · simp only [V', A', supportedAnisotropicCoordinates, ite_eq_right hi, norm_zero]
      constructor <;> norm_num
  have htime' (j : Fin m) : c' j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (htime j).1 (Real.rpow_pos_of_pos hρ r).le,
      (div_le_one (Real.rpow_pos_of_pos hρ r)).mpr (htime j).2⟩
  have hsep' (j k : Fin m) (hjk : c' j ≠ c' k) : ρ ^ (t - r) ≤ |c' j - c' k| := by
    have hne : c j ≠ c k := by intro hh; exact hjk (by simp only [c', hh])
    have heq : c' j - c' k = (c j - c k) / ρ ^ r := by dsimp only [c']; ring
    rw [heq, abs_div, abs_of_pos (Real.rpow_pos_of_pos hρ r), Real.rpow_sub hρ]
    exact div_le_div_of_nonneg_right (hsep j k hne) (Real.rpow_pos_of_pos hρ r).le
  have hR' (j : Fin m) : ‖R' j‖ = 1 := by
    apply stretchedFrame_norm (Real.rpow_pos_of_pos hρ d) (Real.rpow_le_one hρ.le hρ1.le hd)
    simp only [norm_mul, norm_star, hR j, hQ, one_mul]
  have hcompat' (i : Fin n) (j : Fin m) (hij : 0 < p i j) :
      InRectangle (V' i) (z' j) (R' j) ((2 : ℝ) ^ 7 * ρ ^ (0 : ℝ)) ((2 : ℝ) ^ 7 * ρ ^ (e - d)) ∧
      InRectangle (A' i + c' j • V' i) (w' j) (R' j)
        ((2 : ℝ) ^ 7 * ρ ^ (0 + (t - r))) ((2 : ℝ) ^ 7 * ρ ^ (e - d + (t - r))) := by
    have hi : 0 < μ i := by
      rw [hrow i]
      exact hij.trans_le (single_le_sum (fun k _ => hp i k) (mem_univ j))
    have hh := anisotropic_transport_normalization (b := b) (d := d) (r := r) (c₀ := c₀)
      (v₀ := v₀) (x₀ := x₀) hρ hρ1.le hd (by linarith only [hde]) hQ (hR j) (hangle j)
      (hcompat i j hij).1 (hcompat i j hij).2
    have heq : b + e - b - d = e - d := by ring
    simpa only [V', A', c', z', w', R', supportedAnisotropicCoordinates, ite_eq_left hi,
      sub_self, heq, Real.rpow_zero, zero_add, mul_one, show (2 : ℝ) ^ 7 = 128 by norm_num] using hh
  obtain ⟨F, hn, hμ, hV, hA, hshapes, hscore⟩ := exists_aperture_of_dyadic_cover 7 hρ hρ1
    p μ V' A' (fun _ => 0) (fun _ => e - d) c' R' z' w' hp hprob hrow hnorm
    (fun _ => ⟨le_rfl, sub_nonneg.mpr hde, le_rfl⟩) htime' hR' hsep' hcompat'
  have hinj : Function.Injective (fun x : ℝ => (x - c₀) / ρ ^ r) := by
    intro x y hxy
    have hh := congrArg (fun u : ℝ => u * ρ ^ r) hxy
    simp only [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ r).ne'] at hh
    linarith only [hh]
  have htimes := Submission.Lib.BR3PacketAssembly.Information.transportScore_time_comp_injective
    p μ ρ (fun _ => apertureWeight γ 0 (e - d)) c (fun x => (x - c₀) / ρ ^ r) hinj
  change transportScore ρ (fun _ => apertureWeight γ 0 (e - d)) p μ c' = _ at htimes
  rw [htimes] at hscore
  have hweights : transportScore ρ (fun _ => apertureWeight γ b (b + e)) p μ c =
      apertureWeight γ b (b + d) + transportScore ρ (fun _ => apertureWeight γ 0 (e - d)) p μ c := by
    unfold transportScore
    simp only [← sum_mul, hprob, one_mul]
    unfold apertureWeight
    ring
  obtain ⟨π, hb, ha⟩ := hshapes
  refine ⟨F, hn, hμ, hV, hA, hb, ha, ?_⟩
  rw [hweights]
  norm_num only [Nat.cast_ofNat] at hscore
  linarith only [hscore]

/-- Applying a universal root-relative estimate to the constructed residual
law gives the actual conditional localization inequality. Its root benchmark
uses the raw anisotropic coordinates, with no zero-row completion error. -/
theorem anisotropic_residual_root_bound {n m : ℕ} {ρ γ β κ b d e t r c₀ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ)
    (c : Fin m → ℝ) (R z w : Fin m → ℂ) (Q v₀ x₀ : ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hQ : ‖Q‖ = 1) (hR : ∀ j, ‖R j‖ = 1)
    (htime : ∀ j, 0 ≤ c j - c₀ ∧ c j - c₀ ≤ ρ ^ r)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hangle : ∀ j, |(R j * star Q).im| ≤ 48 * ρ ^ d)
    (hcoarse : ∀ i, 0 < μ i →
      InRectangle (V i) v₀ Q (ρ ^ b) (ρ ^ (b + d)) ∧
      InRectangle (A₀ i + c₀ • V i) x₀ Q (ρ ^ (b + r)) (ρ ^ (b + d + r)))
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (R j) (ρ ^ b) (ρ ^ (b + e)) ∧
      InRectangle (A₀ i + c j • V i) (w j) (R j) (ρ ^ (b + t)) (ρ ^ (b + e + t)))
    (Hlocal : ∀ F : ApertureData ρ (t - r) (e - d + (t - r)),
      F.score γ ≤ rootSupremum ρ γ (e - d + (t - r)) F.μ F.V F.A₀ + β * (t - r) + κ) :
    transportScore ρ (fun _ => apertureWeight γ b (b + e)) p μ c ≤
      apertureWeight γ b (b + d) +
        rootSupremum ρ γ (e - d + (t - r)) μ
          (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ (V i))
          (fun i => anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q x₀ (A₀ i + c₀ • V i)) +
        β * (t - r) + κ + 7 * Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨F, hn, hμ, hV, hA, _, _, hscore⟩ := exists_anisotropic_residual_aperture
    hρ hρ1 hd hde p μ V A₀ c R z w Q v₀ x₀ hp hprob hrow hQ hR htime hsep hangle hcoarse hcompat
  have hroot := Hlocal F
  subst n
  have hμeq := eq_of_heq hμ
  have hVeq := eq_of_heq hV
  have hAeq := eq_of_heq hA
  rw [hμeq, hVeq, hAeq] at hroot
  have heq : rootSupremum ρ γ (e - d + (t - r)) μ
      (supportedAnisotropicCoordinates μ (ρ ^ b) (ρ ^ d) Q v₀ V)
      (supportedAnisotropicCoordinates μ (ρ ^ (b + r)) (ρ ^ d) Q x₀ (fun i => A₀ i + c₀ • V i)) =
      rootSupremum ρ γ (e - d + (t - r)) μ
        (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ (V i))
        (fun i => anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q x₀ (A₀ i + c₀ • V i)) :=
    rootSupremum_congr_coordinates
      (fun i hi => by simp only [supportedAnisotropicCoordinates, ite_eq_left hi])
      (fun i hi => by simp only [supportedAnisotropicCoordinates, ite_eq_left hi])
  rw [heq] at hroot
  calc
    _ ≤ apertureWeight γ b (b + d) + F.score γ + 7 * Real.log 16 / Real.log (1 / ρ) := hscore
    _ ≤ apertureWeight γ b (b + d) +
        (rootSupremum ρ γ (e - d + (t - r)) μ
          (fun i => anisotropicCoordinates (ρ ^ b) (ρ ^ d) Q v₀ (V i))
          (fun i => anisotropicCoordinates (ρ ^ (b + r)) (ρ ^ d) Q x₀ (A₀ i + c₀ • V i)) +
          β * (t - r) + κ) + 7 * Real.log 16 / Real.log (1 / ρ) :=
      add_le_add (add_le_add le_rfl hroot) le_rfl
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws
