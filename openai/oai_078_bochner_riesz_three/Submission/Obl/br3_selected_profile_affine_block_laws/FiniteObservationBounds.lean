/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteObservationBounds.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureStandardization
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Lib.BR3PacketFinite.Information (tableMeasure mutualInformation conditional)
open Submission.Lib.BR3ApertureCoherence

/-- The universal aperture estimate applies to an actual finite
observation on its current whole sample, with its ORIGINAL particle map. -/
theorem finiteObservation_score_bound
    {Ω D C : Type*} [Fintype Ω] [Fintype D] [Fintype C]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {n : ℕ} {γ ρ t L β κ h : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ F : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ)
    (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → D)
    (time : D → C) (physical : C → ℝ) (hinj : Function.Injective physical)
    (V A₀ : Fin n → ℂ) (b a : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      physical (time j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, physical (time j) ≠ physical (time k) →
      ρ ^ t ≤ |physical (time j) - physical (time k)|)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (obs ω)) (r (obs ω)) (ρ ^ b (obs ω)) (ρ ^ a (obs ω)) ∧
      InRectangle (A₀ (T ω) + physical (time (obs ω)) • V (T ω))
        (w (obs ω)) (r (obs ω)) (ρ ^ (b (obs ω) + t)) (ρ ^ (a (obs ω) + t)))
    (Hcap : CapMassBound ρ γ L (fiberMass p T) V A₀ h) :
    (∑ ω, p ω * apertureWeight γ (b (obs ω)) (a (obs ω))) -
      mutualInformation (tableMeasure p) T obs / Real.log (1 / ρ) +
      2 * conditional (tableMeasure p) (time ∘ obs) T / Real.log (1 / ρ) ≤ h + β * t + κ := by
  classical
  let F := apertureOfFiniteLaw p T obs V A₀ b a (physical ∘ time) r z w hp hprob hnorm
    hshape hsep hcompat
  have hμ : F.μ = fiberMass p T := by
    funext i
    trans Submission.Lib.BR3PacketFinite.Information.fiberMass p T i
    · exact apertureOfFiniteLaw_particle_marginal p T obs V A₀ b a (physical ∘ time) r z w
        hp hprob hnorm hshape hsep hcompat i
    · unfold Submission.Lib.BR3PacketFinite.Information.fiberMass Submission.Lib.BR3Transport.fiberMass
      apply sum_congr rfl
      intro ω _
      by_cases hω : T ω = i <;> simp only [hω, ite_true, ite_false]
  have hcapF : CapMassBound ρ γ L F.μ F.V F.A₀ h := by
    change CapMassBound ρ γ L F.μ V A₀ h
    rw [hμ]
    exact Hcap
  have hh := Hbound F h hcapF
  have hs := apertureOfFiniteLaw_information_score (γ := γ) hρ hρ1 p T obs time physical hinj V A₀ b a r z w
    hp hprob hnorm hshape hsep hcompat
  change F.score γ = _ at hs
  rw [hs] at hh
  exact hh

/-- The same bound when an observation recovers the physical time only
on the positive part of the current law. -/
theorem finiteObservation_score_bound_of_time_recovery
    {Ω D C : Type*} [Fintype Ω] [Fintype D] [Fintype C]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {n : ℕ} {γ ρ t L β κ h : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ F : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ)
    (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → D)
    (actual : Ω → C) (time : D → C) (physical : C → ℝ) (hinj : Function.Injective physical)
    (V A₀ : Fin n → ℂ) (b a : D → ℝ) (r z w : D → ℂ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : (∑ ω, p ω) = 1)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
      physical (time j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, physical (time j) ≠ physical (time k) →
      ρ ^ t ≤ |physical (time j) - physical (time k)|)
    (hrecover : ∀ ω, 0 < p ω → time (obs ω) = actual ω)
    (hcompat : ∀ ω, 0 < p ω →
      InRectangle (V (T ω)) (z (obs ω)) (r (obs ω)) (ρ ^ b (obs ω)) (ρ ^ a (obs ω)) ∧
      InRectangle (A₀ (T ω) + physical (actual ω) • V (T ω))
        (w (obs ω)) (r (obs ω)) (ρ ^ (b (obs ω) + t)) (ρ ^ (a (obs ω) + t)))
    (Hcap : CapMassBound ρ γ L (fiberMass p T) V A₀ h) :
    (∑ ω, p ω * apertureWeight γ (b (obs ω)) (a (obs ω))) -
      mutualInformation (tableMeasure p) T obs / Real.log (1 / ρ) +
      2 * conditional (tableMeasure p) actual T / Real.log (1 / ρ) ≤ h + β * t + κ := by
  have hh := finiteObservation_score_bound hρ hρ1 Hbound p T obs time physical hinj V A₀ b a r z w
    hp hprob hnorm hshape hsep (fun ω hω => by
      rw [hrecover ω hω]
      exact hcompat ω hω) Hcap
  have htime : time ∘ obs =ᵐ[tableMeasure p] actual := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    exact hrecover ω hω
  rw [Submission.Lib.BR3PacketFinite.Information.conditional_congr_ae (tableMeasure p) htime Filter.EventuallyEq.rfl] at hh
  exact hh

end Submission.Obl.br3_selected_profile_affine_block_laws
