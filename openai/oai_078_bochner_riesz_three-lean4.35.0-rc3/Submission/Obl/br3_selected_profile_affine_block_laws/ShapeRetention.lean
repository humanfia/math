/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ShapeRetention.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ShapeSelection

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- One fixed precision estimate, uniform before every finite alphabet,
shape, cap level and actual joint law introduced later. -/
def ApertureBoundAt (γ β κ ρ K τ : ℝ) : Prop :=
  ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
    ∀ h : ℝ, CapMassBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ

theorem exists_apertureBoundAt {γ β K τ κ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hτ : 0 < τ) (hτK : τ ≤ K) (hκ : 0 < κ)
    (Hbase : ∀ E : ℝ, 0 ≤ E → FiniteBound γ β E) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ApertureBoundAt γ β κ ρ K τ :=
  finiteBound_uniform_aperture hγ hγ1 hτ hτK Hbase κ hκ

theorem conditional_observation_score_le {Ω Q : Type*}
    [Fintype Ω] [DecidableEq Q] {n : ℕ} {ρ γ β κ t L K τ h : ℝ}
    (H : ApertureBoundAt γ β κ ρ K τ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hτt : τ ≤ t) (htL : t ≤ L) (hLK : L ≤ K)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (F : ApertureObservation ρ t L p particle V A)
    (Hcap : CapMassBound ρ γ L (fiberMass p particle) V A h)
    (tag : Ω → Q) (q : Q) (hq : 0 < fiberMass p tag q) :
    (F.condition hp tag q).score γ ≤
      h + β * t - Real.log (fiberMass p tag q) / Real.log (1 / ρ) + κ := by
  have hpq := Obs.condLaw_nonneg hp tag q
  have hpq1 := Obs.sum_condLaw tag hq.ne'
  have hcapq := conditional_particle_cap p hp particle V A tag q hρ hρ1 hq Hcap
  have hh := H t L hτt htL hLK ((F.condition hp tag q).toAperture hpq hpq1) _ hcapq
  rw [ApertureObservation.toAperture_score] at hh
  calc
    _ ≤ (h - Real.log (fiberMass p tag q) / Real.log (1 / ρ)) + β * t + κ := hh
    _ = _ := by ring

/-- Select a constant incoming shape on ONE actual cell, retaining every
previous saturation. The finite shape alphabet is controlled solely by
L and the shape mesh; it is independent of all particle and label counts. -/
theorem select_shape_retaining_saturation {Ω I : Type*} [Fintype Ω] [Fintype I]
    {n : ℕ} {ρ γ β κ L K τ h η b₀ δ ε ν : ℝ}
    (H : ApertureBoundAt γ β κ ρ K τ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ) (hLK : L ≤ K)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (t : I → ℝ)
    (F : ∀ j, ApertureObservation ρ (t j) L p particle V A)
    (ht : ∀ j, τ ≤ t j ∧ t j ≤ L)
    (Hcap : CapMassBound ρ γ L (fiberMass p particle) V A h)
    (j₀ : I) (hη : 0 < η) (hb₀ : 0 ≤ b₀) (hmin : ∀ k, b₀ ≤ (F j₀).b k)
    (hε : 0 ≤ ε) (hν : 0 < ν) (hκε : κ ≤ ε)
    (hδε : δ + 4 * Real.log (Fintype.card
      (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ) / Real.log (1 / ρ) ≤ ε)
    (hsat : ∀ j, h + β * t j - δ ≤ (F j).score γ)
    (hsmall : 2 * (Fintype.card I : ℝ) * ε ≤ ν / 2) :
    ∃ q : Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1),
      ∃ hq : 0 < fiberMass p ((F j₀).shapeTag hη hb₀ (hτ.le.trans (ht j₀).1)) q,
      1 / (2 * (Fintype.card
        (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ)) ≤
        fiberMass p ((F j₀).shapeTag hη hb₀ (hτ.le.trans (ht j₀).1)) q ∧
      (∀ j, h + β * t j -
        Real.log (fiberMass p ((F j₀).shapeTag hη hb₀ (hτ.le.trans (ht j₀).1)) q) /
          Real.log (1 / ρ) - ν ≤
        ((F j).condition hp ((F j₀).shapeTag hη hb₀ (hτ.le.trans (ht j₀).1)) q).score γ) ∧
      h + β * t j₀ -
        Real.log (fiberMass p ((F j₀).shapeTag hη hb₀ (hτ.le.trans (ht j₀).1)) q) /
          Real.log (1 / ρ) - ν - 2 * η ≤
        ((F j₀).selectShape hp hη hb₀ (hτ.le.trans (ht j₀).1) hmin hρ hρ1.le q hq).score γ := by
  classical
  let tag := (F j₀).shapeTag hη hb₀ (hτ.le.trans (ht j₀).1)
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hent : Obs.ent p tag ≤ Real.log (Fintype.card
      (Fin (⌊L / η⌋₊ + 1) × Fin (⌊L / η⌋₊ + 1)) : ℝ) :=
    Obs.ent_le_log_of_card hp hp1 tag (by exact_mod_cast card_le_univ _)
  have hδε' : δ + 4 * Obs.ent p tag / Real.log (1 / ρ) ≤ ε := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hent (by norm_num : (0 : ℝ) ≤ 4)) hell.le
    linarith only [hh, hδε]
  obtain ⟨q, hq, hqmass, hqall⟩ := exists_common_saturated_cell p hp hp1 particle
    (fun j => (F j).label) (fun j ω => (F j).c ((F j).label ω))
    (fun j ω => apertureWeight γ ((F j).b ((F j).label ω)) ((F j).a ((F j).label ω)))
    tag (fun j => h + β * t j) hell hε hν hκε hδε' hsat
    (fun j q hq => conditional_observation_score_le H hρ hρ1 (ht j).1 (ht j).2 hLK
      p hp hp1 particle V A (F j) Hcap tag q hq) hsmall
  refine ⟨q, hq, hqmass, hqall, ?_⟩
  have hloss := (F j₀).selectShape_score hp hη hb₀ (hτ.le.trans (ht j₀).1) hmin
    hρ hρ1.le hγ hγ1 q hq
  have hsat₀ := hqall j₀
  change h + β * t j₀ - Real.log (fiberMass p tag q) / Real.log (1 / ρ) - ν ≤
    ((F j₀).condition hp tag q).score γ at hsat₀
  linarith only [hloss, hsat₀]

end Submission.Obl.br3_selected_profile_affine_block_laws
