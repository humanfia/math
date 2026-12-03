/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalApertures.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.ApertureStandardization

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- A positive sample after conditioning was already positive before it. -/
theorem conditional_law_support {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (tag : Ω → Q) (q : Q) (ω : Ω)
    (hω : 0 < Obs.condLaw p tag q ω) : 0 < p ω := by
  by_contra! h
  have hz : p ω = 0 := le_antisymm h (hp ω)
  simp only [Obs.condLaw, hz, zero_div, ite_self] at hω
  exact (lt_irrefl _ hω)

/-- The conditional particle marginal has the exact inverse-cell-mass
bound, even though the tag may depend on all retained observations. -/
theorem conditional_particle_domination {Ω Q T : Type*} [Fintype Ω]
    [DecidableEq Q] [DecidableEq T] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (tag : Ω → Q) (q : Q) (particle : Ω → T) (i : T) :
    fiberMass (Obs.condLaw p tag q) particle i ≤
      fiberMass p particle i / fiberMass p tag q := by
  have hdom (ω : Ω) : Obs.condLaw p tag q ω ≤
      (1 / fiberMass p tag q) * p ω := by
    unfold Obs.condLaw
    split_ifs
    · simp only [one_div, inv_mul_eq_div]
      exact le_rfl
    · exact mul_nonneg (one_div_nonneg.mpr (fiberMass_nonneg p tag hp q)) (hp ω)
  have hh := Obs.fiberMass_le_mul_of_le hdom particle i
  simpa only [one_div, inv_mul_eq_div] using hh

/-- The original cap bound survives restriction to the current common cell. -/
theorem conditional_particle_cap {Ω Q : Type*} [Fintype Ω] [DecidableEq Q]
    {n : ℕ} {ρ γ L h : ℝ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (tag : Ω → Q) (q : Q)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hq : 0 < fiberMass p tag q)
    (Hcap : CapMassBound ρ γ L (fiberMass p particle) V A h) :
    CapMassBound ρ γ L (fiberMass (Obs.condLaw p tag q) particle) V A
      (h - Real.log (fiberMass p tag q) / Real.log (1 / ρ)) := by
  have hh := Submission.Obl.br3_near_extremizer_coarse_angle_selection.capMassBound_of_domination
    hρ hρ1 hq (conditional_particle_domination p hp tag q particle) Hcap
  convert hh using 1
  simp only [one_div, Real.log_inv]
  ring

namespace ApertureObservation

variable {Ω Q : Type*} [Fintype Ω] [DecidableEq Q] {n : ℕ} {ρ t L : ℝ}
  {p : Ω → ℝ} {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- Condition one observation while retaining its original sample and all
of the other labels on that sample. -/
noncomputable def condition (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (tag : Ω → Q) (q : Q) :
    ApertureObservation ρ t L (Obs.condLaw p tag q) particle V A :=
  F.reweight (Obs.condLaw p tag q) (conditional_law_support p hp tag q)

end ApertureObservation

/-- One precision threshold gives the conditional upper estimates for all
observations, conditioning cells, and finite labels on the current law. -/
theorem uniform_conditional_aperture_observations {Ω Q : Type*}
    [Fintype Ω] [DecidableEq Q] {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (t L : ℝ), τ ≤ t → t ≤ L → L ≤ K → ∀ (n : ℕ)
        (p : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
        (F : ApertureObservation ρ t L p particle V A)
        (hp : ∀ ω, 0 ≤ p ω), (∑ ω, p ω) = 1 →
      ∀ h : ℝ, CapMassBound ρ γ L (fiberMass p particle) V A h →
      ∀ (tag : Ω → Q) (q : Q), 0 < fiberMass p tag q →
        (F.condition hp tag q).score γ ≤
          h + β * t - Real.log (fiberMass p tag q) / Real.log (1 / ρ) + κ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := finiteBound_uniform_aperture hγ hγ1 hτ hτK Hbase κ hκ
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK n p particle V A F hp hp1 h Hcap tag q hq
  have hpq := Obs.condLaw_nonneg hp tag q
  have hpq1 := Obs.sum_condLaw tag hq.ne'
  have hcapq := conditional_particle_cap p hp particle V A tag q hρ
    (hsmall.trans_le (min_le_right _ _)) hq Hcap
  have hh := Hρ ρ hρ hsmall t L hτt htL hLK
    ((F.condition hp tag q).toAperture hpq hpq1) _ hcapq
  rw [ApertureObservation.toAperture_score] at hh
  calc
    _ ≤ (h - Real.log (fiberMass p tag q) / Real.log (1 / ρ)) + β * t + κ := hh
    _ = _ := by ring

/-- Actual saturated aperture observations admit one simultaneous
positive restriction. All of the conditional upper bounds are discharged
from the original cap bound and the universal rate. -/
theorem uniform_select_saturated_apertures {Ω Q I : Type*}
    [Fintype Ω] [Fintype Q] [Fintype I] [DecidableEq Q]
    {γ β K τ κ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (ρ : ℝ) (hρ : 0 < ρ) (hsmall : ρ < min ρ₀ 1),
      ∀ (L : ℝ), L ≤ K → ∀ (n : ℕ) (p : Ω → ℝ) (particle : Ω → Fin n)
        (V A : Fin n → ℂ) (t : I → ℝ)
        (F : ∀ j, ApertureObservation ρ (t j) L p particle V A)
        (hp : ∀ ω, 0 ≤ p ω), (∑ ω, p ω) = 1 →
      (∀ j, τ ≤ t j ∧ t j ≤ L) →
      ∀ h : ℝ, CapMassBound ρ γ L (fiberMass p particle) V A h →
      ∀ (tag : Ω → Q) (δ ε η : ℝ), 0 ≤ ε → 0 < η → κ ≤ ε →
      δ + 4 * Obs.ent p tag / Real.log (1 / ρ) ≤ ε →
      (∀ j, h + β * t j - δ ≤ (F j).score γ) →
      2 * (Fintype.card I : ℝ) * ε ≤ η / 2 →
      ∃ q, 0 < fiberMass p tag q ∧ 1 / (2 * (Fintype.card Q : ℝ)) ≤ fiberMass p tag q ∧
        ∀ j, h + β * t j - Real.log (fiberMass p tag q) / Real.log (1 / ρ) - η ≤
          ((F j).condition hp tag q).score γ := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := uniform_conditional_aperture_observations
    (Ω := Ω) (Q := Q) hγ hγ1 hτ hτK hκ Hbase
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ hsmall L hLK n p particle V A t F hp hp1 ht h Hcap tag δ ε η hε hη hκε hδε hsat hsmallE
  have hell : 0 < Real.log (1 / ρ) :=
    Real.log_pos ((one_lt_div hρ).mpr (hsmall.trans_le (min_le_right _ _)))
  apply exists_common_saturated_cell p hp hp1 particle (fun j => (F j).label)
    (fun j ω => (F j).c ((F j).label ω))
    (fun j ω => apertureWeight γ ((F j).b ((F j).label ω)) ((F j).a ((F j).label ω)))
    tag (fun j => h + β * t j) hell hε hη hκε hδε hsat
  · intro j q hq
    exact Hρ ρ hρ hsmall (t j) L (ht j).1 (ht j).2 hLK n p particle V A
      (F j) hp hp1 h Hcap tag q hq
  · exact hsmallE

end Submission.Obl.br3_selected_profile_affine_block_laws
