/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ScalarTupleRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarObservationRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalTupleRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Obl.br3_isotropic_uniform_rate_gap
open Submission.Lib.BR3Homogenization.FiniteObservations
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

/-- A scalar child may refine its own depth independently of every
physical parent clock. The exact particle or any other common parent
costs zero in this comparison. -/
theorem physical_scalar_surprise_comparison {P : Type*} [Fintype P] {kp : ℕ}
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (T : Ω → P) (particle : Ω → Fin n) (V A : Fin n → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal value : Ω → ℝ)
    (Qp Qp' : Fin kp → Fin 5 → ℝ)
    (hQp : ∀ j, Qp j ∈ matchedProfileDomain m) (hQp' : ∀ j, Qp' j ∈ matchedProfileDomain m)
    (d d' : ℝ) :
    let a := physicalTupleAt ρ m Qp time normal particle V A
    let a' := physicalTupleAt ρ m Qp' time normal particle V A
    let b := scalarGridObservation ρ d value
    let b' := scalarGridObservation ρ d' value
    (∑ ω, p ω * |surprise ρ p (fun ω => (T ω, a ω)) b ω -
      surprise ρ p (fun ω => (T ω, a' ω)) b' ω|) ≤
      4 * (5 + m) * (∑ j, dist (Qp j) (Qp' j)) + 2 * |d - d'| +
      (4 * (kp : ℝ) * physicalRecoveryConstant + 2 * Real.log 2) / Real.log (1 / ρ) := by
  intro a a' b b'
  have hell := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hcomp := normalized_surprise_mean_difference_le p hp
    (fun ω => (T ω, a ω)) b (fun ω => (T ω, a' ω)) b' hell
  have hJ := common_parent_pair_recovery p hp hp1 T a a' b b'
  have hJ' := common_parent_pair_recovery p hp hp1 T a' a b' b
  have hP := obs_condEnt_common_parent_le p hp hp1 T a a'
  have hP' := obs_condEnt_common_parent_le p hp hp1 T a' a
  have hdiv := div_le_div_of_nonneg_right
    (add_le_add (add_le_add hJ hJ') (add_le_add hP hP')) hell.le
  have h1 := physicalTupleAt_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm time normal Qp Qp' hQp hQp'
  have h2 := physicalTupleAt_condEnt_recovery p hp hp1 particle V A hρ hρ1 hm time normal Qp' Qp hQp' hQp
  have h3 := scalarGridObservation_normalized_recovery p hp hp1 hρ hρ1 value d d'
  have h4 := scalarGridObservation_normalized_recovery p hp hp1 hρ hρ1 value d' d
  simp only [dist_comm] at h2
  rw [abs_sub_comm d' d] at h4
  change Obs.condEnt p a a' / _ ≤ _ at h1
  change Obs.condEnt p a' a / _ ≤ _ at h2
  change Obs.condEnt p b b' / _ ≤ _ at h3
  change Obs.condEnt p b' b / _ ≤ _ at h4
  simp only [add_div] at hdiv
  simp only [obs_condEnt_canonical] at hcomp hdiv h1 h2 h3 h4
  linear_combination (norm := ring_nf) hcomp + hdiv + 2 * h1 + 2 * h2 + h3 + h4 <;> norm_num

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
