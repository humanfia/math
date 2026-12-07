/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnisotropicRootComposition.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/AnisotropicRootComposition.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicRootObservation
import Submission.Obl.br3_fixed_shape_cap_standardization.Localization
import Submission.Lib.BR3RootSupremum.RootComposition

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_fixed_shape_cap_standardization (rescale rectangle_rescale_iff rescale_center)

lemma scalar_rectangle_pullback : ScalarRectanglePullback := by
  intro s B A v o z R hs hv
  apply (rectangle_rescale_iff hs o v (o + s • z) R B A).mp
  rw [rescale_center hs.ne']
  exact hv

/-- Compose arbitrary conditional root observations after anisotropic
localization into an actual earlier-time aperture on the original particles.
The coarse time law is unchanged, and the total finite-cover cost is one
`log 16 / ell`, independent of both alphabets and all component masses. -/
theorem exists_anisotropic_root_composition_with_min_depth {n : ℕ} {J : Type*} [Fintype J]
    {ρ γ r L Bmin : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ)
    (μ : Fin n → ℝ) (μ' : J → Fin n → ℝ) (π b d c : J → ℝ)
    (V A₀ : Fin n → ℂ) (Q v₀ x₀ : J → ℂ)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hμ'sum : ∀ j, ∑ i, μ' j i = 1) (hmix : ∀ i, ∑ j, π j * μ' j i = μ i)
    (hb : ∀ j, 0 ≤ b j) (hbmin : ∀ j, Bmin ≤ b j) (hd : ∀ j, 0 ≤ d j) (hQ : ∀ j, ‖Q j‖ = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ r ≤ |c j - c k|)
    (O : ∀ j, RootObservation ρ γ (L - r - b j - d j) (μ' j)
      (fun i => anisotropicCoordinates (ρ ^ b j) (ρ ^ d j) (Q j) (v₀ j) (V i))
      (fun i => anisotropicCoordinates (ρ ^ b j) (ρ ^ d j) (Q j)
        ((ρ ^ r)⁻¹ • x₀ j) ((ρ ^ r)⁻¹ • (A₀ i + c j • V i)))) :
    ∃ F : ApertureData ρ r L,
      F.n = n ∧ HEq F.μ μ ∧ HEq F.V V ∧ HEq F.A₀ A₀ ∧
      (∀ j, Bmin ≤ F.b j) ∧
      (∑ j, π j * (apertureWeight γ (b j) (b j + d j) + (O j).score)) -
        tableInformation (fun i j => π j * μ' j i) / Real.log (1 / ρ) -
        2 * (∑ i, ∑ j, (π j * μ' j i) *
          Real.log (fiberMass (fun j => π j * μ' j i) c (c j) / μ i)) / Real.log (1 / ρ) ≤
        F.score γ + Real.log 16 / Real.log (1 / ρ) := by
  classical
  have hex (j : J) :
      ∃ P : RootObservation ρ γ (L - 0 - r) (μ' j)
        (fun i => (ρ ^ (0 : ℝ))⁻¹ • (V i - 0))
        (fun i => (ρ ^ (0 + r))⁻¹ • (A₀ i + c j • V i - 0)),
        (∀ k, b j ≤ P.b k) ∧ apertureWeight γ (b j) (b j + d j) + (O j).score ≤
          P.score + Real.log 16 / Real.log (1 / ρ) := by
    obtain ⟨P₀, hP₀depth, hP₀⟩ := exists_anisotropic_root_observation_with_depths hρ hρ1 hγ (hb j) (hd j) (hQ j)
      (v₀ j) ((ρ ^ r)⁻¹ • x₀ j) (hμ'sum j) (O j)
    let P : RootObservation ρ γ (L - 0 - r) (μ' j)
        (fun i => (ρ ^ (0 : ℝ))⁻¹ • (V i - 0))
        (fun i => (ρ ^ (0 + r))⁻¹ • (A₀ i + c j • V i - 0)) := {
      P₀ with
      shape := by simpa only [sub_zero] using P₀.shape
      compat := by simpa only [Real.rpow_zero, inv_one, one_smul, sub_zero, zero_add] using P₀.compat
    }
    exact ⟨P, hP₀depth, hP₀⟩
  choose P hPdepth hP using hex
  let F := compose_root_observations scalar_rectangle_pullback hρ (b := 0) (by norm_num)
    μ μ' π V A₀ (fun _ => 0) (fun _ => 0) c hπ hπsum hμ'sum hmix hnorm hc hsep P
  have hscore := compose_root_observations_score scalar_rectangle_pullback hρ (b := 0) (by norm_num)
    μ μ' π V A₀ (fun _ => 0) (fun _ => 0) c hπ hπsum hμ'sum hmix hnorm hc hsep P
  have hmean := sum_le_sum (s := univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hP j) (hπ j))
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, hπsum, one_mul] at hmean
  refine ⟨F, rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_, ?_⟩
  · intro j
    change Bmin ≤ 0 + (P _).b _
    rw [zero_add]
    exact (hbmin _).trans (hPdepth _ _)
  change F.score γ = _ at hscore
  simp only [mul_zero, zero_sub] at hscore
  simp only [mul_add, sum_add_distrib]
  linarith

/-- Score interface to anisotropic composition, retaining the original law. -/
theorem exists_anisotropic_root_composition {n : ℕ} {J : Type*} [Fintype J]
    {ρ γ r L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ)
    (μ : Fin n → ℝ) (μ' : J → Fin n → ℝ) (π b d c : J → ℝ)
    (V A₀ : Fin n → ℂ) (Q v₀ x₀ : J → ℂ)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hμ'sum : ∀ j, ∑ i, μ' j i = 1) (hmix : ∀ i, ∑ j, π j * μ' j i = μ i)
    (hb : ∀ j, 0 ≤ b j) (hd : ∀ j, 0 ≤ d j) (hQ : ∀ j, ‖Q j‖ = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ r ≤ |c j - c k|)
    (O : ∀ j, RootObservation ρ γ (L - r - b j - d j) (μ' j)
      (fun i => anisotropicCoordinates (ρ ^ b j) (ρ ^ d j) (Q j) (v₀ j) (V i))
      (fun i => anisotropicCoordinates (ρ ^ b j) (ρ ^ d j) (Q j)
        ((ρ ^ r)⁻¹ • x₀ j) ((ρ ^ r)⁻¹ • (A₀ i + c j • V i)))) :
    ∃ F : ApertureData ρ r L,
      F.n = n ∧ HEq F.μ μ ∧ HEq F.V V ∧ HEq F.A₀ A₀ ∧
      (∑ j, π j * (apertureWeight γ (b j) (b j + d j) + (O j).score)) -
        tableInformation (fun i j => π j * μ' j i) / Real.log (1 / ρ) -
        2 * (∑ i, ∑ j, (π j * μ' j i) *
          Real.log (fiberMass (fun j => π j * μ' j i) c (c j) / μ i)) / Real.log (1 / ρ) ≤
        F.score γ + Real.log 16 / Real.log (1 / ρ) := by
  obtain ⟨F, hn, hμ, hV, hA, _, hscore⟩ := exists_anisotropic_root_composition_with_min_depth
    (Bmin := 0) hρ hρ1 hγ μ μ' π b d c V A₀ Q v₀ x₀ hπ hπsum hμ'sum hmix hb hb hd hQ hnorm hc hsep O
  exact ⟨F, hn, hμ, hV, hA, hscore⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
