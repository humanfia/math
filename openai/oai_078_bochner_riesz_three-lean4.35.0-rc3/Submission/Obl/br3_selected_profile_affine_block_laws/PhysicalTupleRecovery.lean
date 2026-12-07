/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalTupleRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalObservationRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalTuplePartitions
import Submission.Obl.br3_selected_profile_affine_block_laws.TupleRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.SurpriseComparison
import Submission.Obl.br3_selected_profile_affine_block_laws.ObsCanonical

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3Homogenization.FiniteObservations
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

abbrev PhysicalTupleAtAlphabet {k : ℕ} (ρ m : ℝ) (Q : Fin k → Fin 5 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  (j : Fin k) → PhysicalGridAlphabet ρ m (Q j (Fin.last 4)) (fun c => Q j c.castSucc)
    time normal particle V A

noncomputable abbrev physicalTupleAt {k : ℕ} (ρ m : ℝ) (Q : Fin k → Fin 5 → ℝ)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    PhysicalTupleAtAlphabet ρ m Q time normal particle V A :=
  fun j => physicalGridObservation ρ m (Q j (Fin.last 4)) (fun c => Q j c.castSucc)
    time normal particle V A ω

noncomputable def physicalRecoveryConstant : ℝ :=
  6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)

variable [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Every finite tuple of admissible physical observations has the same
law-independent recovery modulus, summed over its fixed finite list. -/
theorem physicalTupleAt_condEnt_recovery {k : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (Q Q' : Fin k → Fin 5 → ℝ)
    (hQ : ∀ j, Q j ∈ matchedProfileDomain m) (hQ' : ∀ j, Q' j ∈ matchedProfileDomain m) :
    Obs.condEnt p (physicalTupleAt ρ m Q time normal particle V A)
        (physicalTupleAt ρ m Q' time normal particle V A) / Real.log (1 / ρ) ≤
      (5 + m) * (∑ j, dist (Q j) (Q' j)) +
        (k : ℝ) * physicalRecoveryConstant / Real.log (1 / ρ) := by
  have hell := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := obs_condEnt_tuple_recovery_le p hp hp1
    (fun j => physicalGridObservation ρ m (Q j (Fin.last 4)) (fun c => Q j c.castSucc)
      time normal particle V A)
    (fun j => physicalGridObservation ρ m (Q' j (Fin.last 4)) (fun c => Q' j c.castSucc)
      time normal particle V A)
  have hd := div_le_div_of_nonneg_right hh hell.le
  rw [sum_div] at hd
  calc
    _ ≤ ∑ j, Obs.condEnt p
        (physicalGridObservation ρ m (Q j (Fin.last 4)) (fun c => Q j c.castSucc) time normal particle V A)
        (physicalGridObservation ρ m (Q' j (Fin.last 4)) (fun c => Q' j c.castSucc) time normal particle V A) / Real.log (1 / ρ) := by
      simpa only [obs_condEnt_canonical, physicalTupleAt] using! hd
    _ ≤ ∑ j, ((5 + m) * dist (Q j) (Q' j) + physicalRecoveryConstant / Real.log (1 / ρ)) := by
      apply sum_le_sum
      intro j _
      exact physicalGridObservation_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm
        time normal (Q j) (Q' j) (hQ j) (hQ' j)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem common_parent_pair_recovery {P X X' Y Y' : Type*}
    [Fintype P] [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (T : Ω → P) (a : Ω → X) (a' : Ω → X') (b : Ω → Y) (b' : Ω → Y') :
    Obs.condEnt p (fun ω => ((T ω, a ω), b ω)) (fun ω => ((T ω, a' ω), b' ω)) ≤
      Obs.condEnt p a a' + Obs.condEnt p b b' := by
  have heq : Obs.condEnt p (fun ω => ((T ω, a ω), b ω)) (fun ω => ((T ω, a' ω), b' ω)) =
      Obs.condEnt p (fun ω => (T ω, (a ω, b ω))) (fun ω => (T ω, (a' ω, b' ω))) := by
    apply Obs.condEnt_congr
    · intro ω ω'
      simp only [Prod.mk.injEq, and_assoc]
    · intro ω ω'
      simp only [Prod.mk.injEq, and_assoc]
  rw [heq]
  exact (obs_condEnt_common_parent_le p hp hp1 T _ _).trans
    (obs_condEnt_pair_recovery_le p hp hp1 a b a' b')

/-- Sampled surprises of arbitrary finite physical tests have a modulus.
The parent may contain the exact particle or any other common finite
observation; no surprise or entropy of that common parent is charged. -/
theorem physical_tuple_surprise_comparison {P : Type*} [Fintype P]
    {kp kc : ℕ} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (T : Ω → P) (particle : Ω → Fin n) (V A : Fin n → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (Qp Qp' : Fin kp → Fin 5 → ℝ) (Qc Qc' : Fin kc → Fin 5 → ℝ)
    (hQp : ∀ j, Qp j ∈ matchedProfileDomain m) (hQp' : ∀ j, Qp' j ∈ matchedProfileDomain m)
    (hQc : ∀ j, Qc j ∈ matchedProfileDomain m) (hQc' : ∀ j, Qc' j ∈ matchedProfileDomain m) :
    let a := physicalTupleAt ρ m Qp time normal particle V A
    let a' := physicalTupleAt ρ m Qp' time normal particle V A
    let b := physicalTupleAt ρ m Qc time normal particle V A
    let b' := physicalTupleAt ρ m Qc' time normal particle V A
    (∑ ω, p ω * |surprise ρ p (fun ω => (T ω, a ω)) b ω -
      surprise ρ p (fun ω => (T ω, a' ω)) b' ω|) ≤
      4 * (5 + m) * (∑ j, dist (Qp j) (Qp' j)) +
      2 * (5 + m) * (∑ j, dist (Qc j) (Qc' j)) +
      (4 * (kp : ℝ) + 2 * (kc : ℝ)) * physicalRecoveryConstant / Real.log (1 / ρ) := by
  intro a a' b b'
  have hell := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hcomp := normalized_surprise_mean_difference_le p hp
    (fun ω => (T ω, a ω)) b (fun ω => (T ω, a' ω)) b' hell
  have hJ := common_parent_pair_recovery p hp hp1 T a a' b b'
  have hJ' := common_parent_pair_recovery p hp hp1 T a' a b' b
  have hP := obs_condEnt_common_parent_le p hp hp1 T a a'
  have hP' := obs_condEnt_common_parent_le p hp hp1 T a' a
  have hraw := add_le_add (add_le_add hJ hJ') (add_le_add hP hP')
  have hdiv := div_le_div_of_nonneg_right hraw hell.le
  have h1 := physicalTupleAt_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm time normal Qp Qp' hQp hQp'
  have h2 := physicalTupleAt_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm time normal Qp' Qp hQp' hQp
  have h3 := physicalTupleAt_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm time normal Qc Qc' hQc hQc'
  have h4 := physicalTupleAt_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm time normal Qc' Qc hQc' hQc
  simp only [dist_comm] at h2 h4
  change Obs.condEnt p a a' / _ ≤ _ at h1
  change Obs.condEnt p a' a / _ ≤ _ at h2
  change Obs.condEnt p b b' / _ ≤ _ at h3
  change Obs.condEnt p b' b / _ ≤ _ at h4
  simp only [add_div] at hdiv
  simp only [obs_condEnt_canonical] at hcomp hdiv h1 h2 h3 h4
  linear_combination (norm := ring_nf) hcomp + hdiv + 2 * h1 + 2 * h2 + h3 + h4 <;> norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
