/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherenceApertureBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AngleBand
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteObservationBounds
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Lib.BR3PacketFinite.Information
  (tableMeasure mutualInformation conditional conditional_congr_ae)
open Submission.Obl.br3_particle_predictable_angle_localization (angleFrame angleFrame_norm)

namespace SameTimePair

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ρ b e t : ℝ}

theorem common_score_le_of_aperture_bound (F : SameTimePair ρ b e t Ω)
    {L γ β κ h d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + β * t + κ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hhor : b + d + t ≤ L)
    (V A : Fin F.particleCount → ℂ) (clock : Fin F.timeCount → ℝ)
    (hclock : Function.Injective clock) (hrange : ∀ c, clock c ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ c c', clock c ≠ clock c' → ρ ^ t ≤ |clock c - clock c'|)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2)
    (hV : ∀ ω, 0 < F.p ω → F.V ω = V (F.particle ω))
    (hX : ∀ ω, 0 < F.p ω → F.X ω = A (F.particle ω) + clock (F.time ω) • V (F.particle ω))
    (Hcap : CapMassBound ρ γ L (fiberMass F.p F.particle) V A h) :
    F.score (apertureWeight γ b (b + d)) (F.common d) ≤ h + β * t + κ := by
  classical
  let T : F.CommonAlphabet d → Fin F.timeCount := fun q => q.val.1
  let R : F.CommonAlphabet d → ℂ := fun q => angleFrame (ρ ^ d) F.leftFrame q.val.2.1
  let Z : F.CommonAlphabet d → ℂ := fun q =>
    RectangleGrids.origin (ρ ^ b) (ρ ^ b * ρ ^ d) (R q) q.val.2.2.1
  let W : F.CommonAlphabet d → ℂ := fun q =>
    RectangleGrids.origin (ρ ^ b * ρ ^ t) ((ρ ^ b * ρ ^ d) * ρ ^ t) (R q) q.val.2.2.2
  have hshape (q : F.CommonAlphabet d) :
      0 ≤ b ∧ b ≤ b + d ∧ b + d + t ≤ L ∧ clock (T q) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖R q‖ = 1 :=
    ⟨hb, by linarith, hhor, hrange _, angleFrame_norm _ F.leftFrame F.left_unit _⟩
  have hcompat (ω : Ω) (hω : 0 < F.p ω) :
      InRectangle (V (F.particle ω)) (Z (F.common d ω)) (R (F.common d ω)) (ρ ^ b) (ρ ^ (b + d)) ∧
      InRectangle (A (F.particle ω) + clock (T (F.common d ω)) • V (F.particle ω))
        (W (F.common d ω)) (R (F.common d ω)) (ρ ^ (b + t)) (ρ ^ (b + d + t)) := by
    have hh := CommonObservations.obs_geometry (Real.rpow_pos_of_pos hρ b)
      (Real.rpow_pos_of_pos hρ d) (Real.rpow_pos_of_pos hρ t) F.leftFrame F.left_unit
      F.left F.time F.V F.X ω
    dsimp only at hh
    rw [hV ω hω, hX ω hω] at hh
    simpa only [Real.rpow_add hρ] using ⟨hh.2.2.1, hh.2.2.2⟩
  have hh := finiteObservation_score_bound hρ hρ1 Hbound F.p F.particle (F.common d)
    T clock hclock V A (fun _ => b) (fun _ => b + d) R Z W F.nonneg F.prob hnorm hshape
    (fun q q' h => hsep (T q) (T q') h) hcompat Hcap
  have ht : T ∘ F.common d = F.time := rfl
  rw [← sum_mul, F.prob, one_mul, ht] at hh
  exact hh

/-- The actual intersection alphabet also satisfies the original finite
cap estimate. The recorded time is preserved on every positive sample. -/
theorem intersection_score_le_of_aperture_bound (F : SameTimePair ρ b e t Ω)
    {L γ β κ h d ξ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + β * t + κ)
    (hbi : 0 ≤ b + e - d - ξ) (hgap : 0 ≤ d + ξ) (hhor : b + e + t ≤ L)
    (V A : Fin F.particleCount → ℂ) (clock : Fin F.timeCount → ℝ)
    (hclock : Function.Injective clock) (hrange : ∀ c, clock c ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ c c', clock c ≠ clock c' → ρ ^ t ≤ |clock c - clock c'|)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2)
    (hV : ∀ ω, 0 < F.p ω → F.V ω = V (F.particle ω))
    (hX : ∀ ω, 0 < F.p ω → F.X ω = A (F.particle ω) + clock (F.time ω) • V (F.particle ω))
    (Hcap : CapMassBound ρ γ L (fiberMass F.p F.particle) V A h) :
    F.score (apertureWeight γ (b + e - d - ξ) (b + e)) (F.intersection d ξ) ≤ h + β * t + κ := by
  classical
  let T : F.IntersectionAlphabet d ξ → Fin F.timeCount := fun q => F.leftTime q.val.1
  let R : F.IntersectionAlphabet d ξ → ℂ := fun q => F.leftFrame q.val.1
  let Z : F.IntersectionAlphabet d ξ → ℂ := fun q =>
    RectangleGrids.origin (ρ ^ (b + e) / ρ ^ (d + ξ)) (ρ ^ (b + e)) (R q) q.val.2.2.1
  let W : F.IntersectionAlphabet d ξ → ℂ := fun q =>
    RectangleGrids.origin ((ρ ^ (b + e) / ρ ^ (d + ξ)) * ρ ^ t)
      (ρ ^ (b + e) * ρ ^ t) (R q) q.val.2.2.2
  have hshape (q : F.IntersectionAlphabet d ξ) :
      0 ≤ b + e - d - ξ ∧ b + e - d - ξ ≤ b + e ∧ b + e + t ≤ L ∧
        clock (T q) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖R q‖ = 1 :=
    ⟨hbi, by linarith, hhor, hrange _, F.left_unit _⟩
  have hpow : ρ ^ (b + e) / ρ ^ (d + ξ) = ρ ^ (b + e - d - ξ) := by
    rw [← Real.rpow_sub hρ]
    congr 1
    ring
  have ht (ω : Ω) (hω : 0 < F.p ω) : T (F.intersection d ξ ω) = F.time ω :=
    (F.times ω hω).1.symm
  have hcompat (ω : Ω) (hω : 0 < F.p ω) :
      InRectangle (V (F.particle ω)) (Z (F.intersection d ξ ω)) (R (F.intersection d ξ ω))
        (ρ ^ (b + e - d - ξ)) (ρ ^ (b + e)) ∧
      InRectangle (A (F.particle ω) + clock (T (F.intersection d ξ ω)) • V (F.particle ω))
        (W (F.intersection d ξ ω)) (R (F.intersection d ξ ω))
          (ρ ^ (b + e - d - ξ + t)) (ρ ^ (b + e + t)) := by
    have hh := IntersectionObservations.obs_geometry (Real.rpow_pos_of_pos hρ (b + e))
      (Real.rpow_pos_of_pos hρ (d + ξ)) (Real.rpow_pos_of_pos hρ t) F.leftFrame F.left_unit
      F.left F.right F.V F.X ω
    dsimp only at hh
    rw [hV ω hω, hX ω hω] at hh
    have hv : InRectangle (V (F.particle ω)) (Z (F.intersection d ξ ω)) (R (F.intersection d ξ ω))
        (ρ ^ (b + e) / ρ ^ (d + ξ)) (ρ ^ (b + e)) := hh.2.2.2.1
    have hx : InRectangle (A (F.particle ω) + clock (F.time ω) • V (F.particle ω))
        (W (F.intersection d ξ ω)) (R (F.intersection d ξ ω))
          ((ρ ^ (b + e) / ρ ^ (d + ξ)) * ρ ^ t) (ρ ^ (b + e) * ρ ^ t) := hh.2.2.2.2
    rw [hpow] at hv hx
    rw [ht ω hω]
    have hrect := And.intro hv hx
    simpa only [Real.rpow_add hρ] using hrect
  have hh := finiteObservation_score_bound hρ hρ1 Hbound F.p F.particle (F.intersection d ξ)
    T clock hclock V A (fun _ => b + e - d - ξ) (fun _ => b + e) R Z W F.nonneg F.prob hnorm hshape
    (fun q q' h => hsep (T q) (T q') h) hcompat Hcap
  have htime : T ∘ F.intersection d ξ =ᵐ[tableMeasure F.p] F.time := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive F.p F.nonneg] with ω hω
    exact ht ω hω
  rw [← sum_mul, F.prob, one_mul, conditional_congr_ae (tableMeasure F.p) htime Filter.EventuallyEq.rfl] at hh
  exact hh

/-- The fixed-band inequality with BOTH constructed-aperture upper bounds
supplied by the original universal finite rate, uniformly in all alphabets. -/
theorem uniform_angle_band_defect {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L b e d ξ : ℝ), τ ≤ t → t ≤ L → L ≤ K →
      ∀ (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω],
      ∀ (F : SameTimePair ρ b e t Ω),
      0 ≤ b → 0 ≤ d → d ≤ e → 0 ≤ d + ξ → 0 ≤ b + e - d - ξ → b + e + t ≤ L →
      ∀ (V A : Fin F.particleCount → ℂ) (clock : Fin F.timeCount → ℝ),
      Function.Injective clock → (∀ c, clock c ∈ Set.Icc (0 : ℝ) 1) →
      (∀ c c', clock c ≠ clock c' → ρ ^ t ≤ |clock c - clock c'|) →
      (∀ i, ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2) →
      (∀ ω, 0 < F.p ω → F.V ω = V (F.particle ω)) →
      (∀ ω, 0 < F.p ω → F.X ω = A (F.particle ω) + clock (F.time ω) • V (F.particle ω)) →
      ∀ (h ηleft ηright error : ℝ), CapMassBound ρ γ L (fiberMass F.p F.particle) V A h →
      (∀ ω, 0 < F.p ω → |(F.rightFrame (F.right ω) * star (F.leftFrame (F.left ω))).im| ≤ ρ ^ d) →
      (∀ ω, 0 < F.p ω → ρ ^ (d + ξ) ≤ |(F.rightFrame (F.right ω) / F.leftFrame (F.left ω)).im|) →
      Submission.Lib.BR3PacketFinite.Information.information (tableMeasure F.p) F.left F.right F.particle ≤
        conditional (tableMeasure F.p) F.time F.particle + error →
      h + β * t - ηleft ≤ F.score (apertureWeight γ b (b + e)) F.left →
      h + β * t - ηright ≤ F.score (apertureWeight γ b (b + e)) F.right →
      2 * γ * (e - d) ≤ ηleft + ηright + 2 * κ + (1 + γ) * ξ +
        (Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ) + error) / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture hγ hγ1 hτ hτK Hbase κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L b e d ξ ht htL hLK Ω _ _ _ F hb hd hde hgap hbi hhor
    V A clock hclock hrange hsep hnorm hV hX h ηleft ηright error Hcap hupper hlower hdep hleft hright
  have hρ1 : ρ < 1 := hsmall.trans_le (min_le_right _ _)
  have Hbound := Hρ ρ hρ hsmall t L ht htL hLK
  have hc := F.common_score_le_of_aperture_bound hρ hρ1 Hbound hb hd (by linarith)
    V A clock hclock hrange hsep hnorm hV hX Hcap
  have hi := F.intersection_score_le_of_aperture_bound hρ hρ1 Hbound hbi hgap hhor
    V A clock hclock hrange hsep hnorm hV hX Hcap
  have hh := F.angle_band_defect hρ hρ1 hd hde hupper hlower hdep hleft hright hc hi
  linarith only [hh]

end SameTimePair

end Submission.Obl.br3_selected_profile_affine_block_laws
