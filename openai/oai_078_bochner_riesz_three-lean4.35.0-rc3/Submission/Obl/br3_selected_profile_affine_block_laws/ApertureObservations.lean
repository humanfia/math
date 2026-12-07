/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ApertureObservations.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.RetainedScores
import Submission.Obl.br3_selected_profile_affine_block_laws.LocalScores
import Submission.Obl.br3_near_extremizer_coarse_angle_selection.EdgeConditioning

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- An aperture observation on the whole current joint sample. Its
particle is the original particle; old labels remain available on Ω. -/
structure ApertureObservation {Ω : Type*} [Fintype Ω] {n : ℕ}
    (ρ t L : ℝ) (p : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) where
  k : ℕ
  label : Ω → Fin k
  b : Fin k → ℝ
  a : Fin k → ℝ
  c : Fin k → ℝ
  r : Fin k → ℂ
  z : Fin k → ℂ
  w : Fin k → ℂ
  norm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A i‖ ≤ 2
  shape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
    c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1
  sep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|
  compat : ∀ ω, 0 < p ω →
    InRectangle (V (particle ω)) (z (label ω)) (r (label ω))
      (ρ ^ b (label ω)) (ρ ^ a (label ω)) ∧
    InRectangle (A (particle ω) + c (label ω) • V (particle ω))
      (w (label ω)) (r (label ω)) (ρ ^ (b (label ω) + t)) (ρ ^ (a (label ω) + t))

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ} {p : Ω → ℝ}
  {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- Reweight the current joint law without creating positive samples. -/
def reweight (F : ApertureObservation ρ t L p particle V A)
    (q : Ω → ℝ) (hsupport : ∀ ω, 0 < q ω → 0 < p ω) :
    ApertureObservation ρ t L q particle V A :=
  { F with compat := fun ω hω => F.compat ω (hsupport ω hω) }

/-- Push only the observed particle and aperture label to a finite table.
This recoding does not turn the old labels into new particles. -/
noncomputable def toAperture (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) : ApertureData ρ t L where
  n := n
  m := F.k
  p := fun i j => Obs.push p (fun ω => (particle ω, F.label ω)) (i, j)
  μ := fiberMass p particle
  ν := fiberMass p F.label
  V := V
  A₀ := A
  b := F.b
  a := F.a
  c := F.c
  r := F.r
  z := F.z
  w := F.w
  nonneg := fun i j => Obs.push_nonneg hp _ _
  prob := by
    rw [← Fintype.sum_prod_type]
    exact (Obs.sum_push p _).trans hp1
  row := by
    intro i
    unfold Obs.push fiberMass
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    by_cases hi : particle ω = i <;> simp [Prod.mk.injEq, hi]
  col := by
    intro j
    unfold Obs.push fiberMass
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    by_cases hj : F.label ω = j <;> simp [Prod.mk.injEq, hj]
  norm := F.norm
  shape := F.shape
  sep := F.sep
  compat := by
    intro i j hij
    obtain ⟨ω, _, hω⟩ := (sum_pos_iff_of_nonneg
      (fun ω _ => ite_nonneg (hp ω) le_rfl)).mp hij
    by_cases heq : (particle ω, F.label ω) = (i, j)
    · have hh := F.compat ω (by simpa only [ite_eq_left heq] using hω)
      simpa only [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2] using hh
    · simp only [ite_eq_right heq] at hω
      exact (lt_irrefl _ hω).elim

noncomputable def score (F : ApertureObservation ρ t L p particle V A) (γ : ℝ) : ℝ :=
  observationScore p particle F.label (fun ω => F.c (F.label ω))
    (fun ω => apertureWeight γ (F.b (F.label ω)) (F.a (F.label ω))) (Real.log (1 / ρ))

end ApertureObservation

/-- The variable-column aperture score in the original observation convention. -/
theorem ApertureData.score_eq_observationScore {ρ t L : ℝ}
    (F : ApertureData ρ t L) (γ : ℝ) :
    F.score γ = observationScore (Function.uncurry F.p) Prod.fst Prod.snd
      (fun ω => F.c ω.2) (fun ω => apertureWeight γ (F.b ω.2) (F.a ω.2))
      (Real.log (1 / ρ)) := by
  have heq := Obs.frozen_score_sum_eq F.p (fun i => ∑ j, F.p i j)
    (fun j => ∑ i, F.p i j) F.c F.nonneg (fun _ => rfl) (fun _ => rfl)
  have hw : (∑ j, (∑ i, F.p i j) * apertureWeight γ (F.b j) (F.a j)) =
      ∑ ω : Fin F.n × Fin F.m, F.p ω.1 ω.2 * apertureWeight γ (F.b ω.2) (F.a ω.2) := by
    simp_rw [sum_mul]
    rw [sum_comm, Fintype.sum_prod_type]
  unfold ApertureData.score apertureTableScore logTransport observationScore Obs.score
  rw [hw, heq, show Obs.tableLaw F.p = Function.uncurry F.p from rfl]
  dsimp only [Function.uncurry]
  ring

namespace ApertureObservation

variable {Ω : Type*} [Fintype Ω] {n : ℕ} {ρ t L : ℝ} {p : Ω → ℝ}
  {particle : Ω → Fin n} {V A : Fin n → ℂ}

/-- Recoding an observation preserves its score exactly on the whole law. -/
theorem toAperture_score (F : ApertureObservation ρ t L p particle V A)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (γ : ℝ) :
    (F.toAperture hp hp1).score γ = F.score γ := by
  classical
  rw [ApertureData.score_eq_observationScore]
  change observationScore (Obs.push p (fun ω => (particle ω, F.label ω)))
    Prod.fst Prod.snd (fun ω => F.c ω.2)
    (fun ω => apertureWeight γ (F.b ω.2) (F.a ω.2)) (Real.log (1 / ρ)) = _
  unfold ApertureObservation.score observationScore
  rw [Obs.score_push]
  unfold Obs.push
  rw [sum_fiberMass_mul_all]

end ApertureObservation

end Submission.Obl.br3_selected_profile_affine_block_laws
