/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalCoherencePair.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceApertureBounds
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalApertures

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Lib.BR3PacketFinite.Information (tableMeasure mutualInformation conditional)
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Two actual same-time apertures, with their original physical particle
coordinates and cap bound retained on the CURRENT sample law. -/
structure PhysicalCoherencePair (γ ρ b e t L : ℝ) (Ω : Type*) [Fintype Ω] where
  pair : SameTimePair ρ b e t Ω
  V : Fin pair.particleCount → ℂ
  A : Fin pair.particleCount → ℂ
  clock : Fin pair.timeCount → ℝ
  clock_injective : Function.Injective clock
  clock_range : ∀ c, clock c ∈ Set.Icc (0 : ℝ) 1
  clock_sep : ∀ c c', clock c ≠ clock c' → ρ ^ t ≤ |clock c - clock c'|
  norm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2
  velocity : ∀ ω, 0 < pair.p ω → pair.V ω = V (pair.particle ω)
  position : ∀ ω, 0 < pair.p ω → pair.X ω = A (pair.particle ω) + clock (pair.time ω) • V (pair.particle ω)
  level : ℝ
  cap : CapMassBound ρ γ L (fiberMass pair.p pair.particle) V A level
  shape : 0 ≤ b ∧ 0 ≤ e ∧ b + e + t ≤ L

namespace PhysicalCoherencePair

variable {Ω : Type*} [Fintype Ω] {γ ρ b e t L : ℝ}

/-- Restrict the whole current pair to one actual positive partition
class; the cap level has exactly the logarithmic probability shift. -/
noncomputable def condition (F : PhysicalCoherencePair γ ρ b e t L Ω)
    {J : Type*} [DecidableEq J] (tag : Ω → J) (j : J)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hj : 0 < fiberMass F.pair.p tag j) :
    PhysicalCoherencePair γ ρ b e t L Ω := by
  let q := Obs.condLaw F.pair.p tag j
  have hsupport (ω : Ω) (hω : 0 < q ω) : 0 < F.pair.p ω :=
    conditional_law_support F.pair.p F.pair.nonneg tag j ω hω
  let P : SameTimePair ρ b e t Ω := {
    F.pair with
    p := q
    nonneg := Obs.condLaw_nonneg F.pair.nonneg tag j
    prob := Obs.sum_condLaw tag hj.ne'
    times := fun ω hω => F.pair.times ω (hsupport ω hω)
    compat := fun ω hω => F.pair.compat ω (hsupport ω hω) }
  exact {
    pair := P
    V := F.V
    A := F.A
    clock := F.clock
    clock_injective := F.clock_injective
    clock_range := F.clock_range
    clock_sep := F.clock_sep
    norm := F.norm
    velocity := fun ω hω => F.velocity ω (hsupport ω hω)
    position := fun ω hω => F.position ω (hsupport ω hω)
    level := F.level - Real.log (fiberMass F.pair.p tag j) / Real.log (1 / ρ)
    cap := conditional_particle_cap F.pair.p F.pair.nonneg F.pair.particle F.V F.A
      tag j hρ hρ1 hj F.cap
    shape := F.shape }

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

noncomputable def leftScore (F : PhysicalCoherencePair γ ρ b e t L Ω) : ℝ :=
  F.pair.score (apertureWeight γ b (b + e)) F.pair.left

noncomputable def rightScore (F : PhysicalCoherencePair γ ρ b e t L Ω) : ℝ :=
  F.pair.score (apertureWeight γ b (b + e)) F.pair.right

theorem leftScore_le (F : PhysicalCoherencePair γ ρ b e t L Ω)
    {β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + β * t + κ) :
    F.leftScore ≤ F.level + β * t + κ := by
  have hh := finiteObservation_score_bound_of_time_recovery hρ hρ1 Hbound F.pair.p F.pair.particle
    F.pair.left F.pair.time F.pair.leftTime F.clock F.clock_injective F.V F.A
    (fun _ => b) (fun _ => b + e) F.pair.leftFrame F.pair.leftV F.pair.leftX
    F.pair.nonneg F.pair.prob F.norm
    (fun j => ⟨F.shape.1, by linarith [F.shape.2.1], F.shape.2.2, F.clock_range _, F.pair.left_unit _⟩)
    (fun _ _ h => F.clock_sep _ _ h) (fun ω hω => (F.pair.times ω hω).1.symm)
    (fun ω hω => by
      have hg := And.intro (F.pair.compat ω hω).1 (F.pair.compat ω hω).2.1
      rw [F.velocity ω hω, F.position ω hω] at hg
      simpa only [Real.rpow_add hρ] using hg) F.cap
  rw [← sum_mul, F.pair.prob, one_mul] at hh
  exact hh

theorem rightScore_le (F : PhysicalCoherencePair γ ρ b e t L Ω)
    {β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (Hbound : ∀ G : ApertureData ρ t L, ∀ h : ℝ,
      CapMassBound ρ γ L G.μ G.V G.A₀ h → G.score γ ≤ h + β * t + κ) :
    F.rightScore ≤ F.level + β * t + κ := by
  have hh := finiteObservation_score_bound_of_time_recovery hρ hρ1 Hbound F.pair.p F.pair.particle
    F.pair.right F.pair.time F.pair.rightTime F.clock F.clock_injective F.V F.A
    (fun _ => b) (fun _ => b + e) F.pair.rightFrame F.pair.rightV F.pair.rightX
    F.pair.nonneg F.pair.prob F.norm
    (fun j => ⟨F.shape.1, by linarith [F.shape.2.1], F.shape.2.2, F.clock_range _, F.pair.right_unit _⟩)
    (fun _ _ h => F.clock_sep _ _ h) (fun ω hω => (F.pair.times ω hω).2.symm)
    (fun ω hω => by
      have hg := And.intro (F.pair.compat ω hω).2.2.1 (F.pair.compat ω hω).2.2.2
      rw [F.velocity ω hω, F.position ω hω] at hg
      simpa only [Real.rpow_add hρ] using hg) F.cap
  rw [← sum_mul, F.pair.prob, one_mul] at hh
  exact hh

end PhysicalCoherencePair

end Submission.Obl.br3_selected_profile_affine_block_laws
