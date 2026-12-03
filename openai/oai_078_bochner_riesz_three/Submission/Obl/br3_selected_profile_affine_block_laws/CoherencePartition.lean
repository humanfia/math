/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CoherencePartition.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalCoherencePair
import Submission.Obl.br3_selected_profile_affine_block_laws.EntropyBridge

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport Submission.Lib.BR3RootSupremum Submission.Lib.BR3RateModel
open Submission.Obl.br3_isotropic_uniform_rate_gap

namespace PhysicalCoherencePair

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {γ ρ b e t L : ℝ}

theorem leftScore_eq_obs (F : PhysicalCoherencePair γ ρ b e t L Ω) :
    F.leftScore = observationScore F.pair.p F.pair.particle F.pair.left F.pair.time
      (fun _ => apertureWeight γ b (b + e)) (Real.log (1 / ρ)) := by
  unfold leftScore SameTimePair.score CoherenceInformation.score
  rw [mutualInformation_tableMeasure_eq_obs F.pair.p F.pair.nonneg F.pair.prob,
    conditional_tableMeasure_eq_obs F.pair.p F.pair.nonneg F.pair.prob]
  unfold observationScore Obs.score
  rw [← sum_mul, F.pair.prob, one_mul]
  ring

theorem rightScore_eq_obs (F : PhysicalCoherencePair γ ρ b e t L Ω) :
    F.rightScore = observationScore F.pair.p F.pair.particle F.pair.right F.pair.time
      (fun _ => apertureWeight γ b (b + e)) (Real.log (1 / ρ)) := by
  unfold rightScore SameTimePair.score CoherenceInformation.score
  rw [mutualInformation_tableMeasure_eq_obs F.pair.p F.pair.nonneg F.pair.prob,
    conditional_tableMeasure_eq_obs F.pair.p F.pair.nonneg F.pair.prob]
  unfold observationScore Obs.score
  rw [← sum_mul, F.pair.prob, one_mul]
  ring

variable {J : Type*} [DecidableEq J]

/-- Complete a zero-weight partition class by the original normalized
pair. Every positive class is exactly the actual conditional whole law. -/
noncomputable def component (F : PhysicalCoherencePair γ ρ b e t L Ω)
    (tag : Ω → J) (j : J) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    PhysicalCoherencePair γ ρ b e t L Ω :=
  if hj : 0 < fiberMass F.pair.p tag j then F.condition tag j hρ hρ1 hj else F

lemma mass_zero_of_not_pos (F : PhysicalCoherencePair γ ρ b e t L Ω)
    (tag : Ω → J) (j : J) (hj : ¬0 < fiberMass F.pair.p tag j) : fiberMass F.pair.p tag j = 0 :=
  le_antisymm (le_of_not_gt hj) (fiberMass_nonneg F.pair.p tag F.pair.nonneg j)

variable [Fintype J]

theorem leftScore_le_components (F : PhysicalCoherencePair γ ρ b e t L Ω)
    (tag : Ω → J) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    F.leftScore ≤ (∑ j, fiberMass F.pair.p tag j * (F.component tag j hρ hρ1).leftScore) +
      3 * Obs.ent F.pair.p tag / Real.log (1 / ρ) := by
  classical
  have hs := observationScore_le_split F.pair.p F.pair.nonneg F.pair.prob
    F.pair.particle F.pair.left F.pair.time (fun _ => apertureWeight γ b (b + e)) tag
    (Real.log_pos ((one_lt_div hρ).mpr hρ1))
  have hpoint (j : J) : fiberMass F.pair.p tag j *
      observationScore (Obs.condLaw F.pair.p tag j) F.pair.particle F.pair.left F.pair.time
        (fun _ => apertureWeight γ b (b + e)) (Real.log (1 / ρ)) =
      fiberMass F.pair.p tag j * (F.component tag j hρ hρ1).leftScore := by
    by_cases hj : 0 < fiberMass F.pair.p tag j
    · rw [component, dif_pos hj, leftScore_eq_obs]
      rfl
    · rw [F.mass_zero_of_not_pos tag j hj, zero_mul, zero_mul]
  rw [← F.leftScore_eq_obs] at hs
  simpa only [hpoint] using hs

theorem rightScore_le_components (F : PhysicalCoherencePair γ ρ b e t L Ω)
    (tag : Ω → J) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    F.rightScore ≤ (∑ j, fiberMass F.pair.p tag j * (F.component tag j hρ hρ1).rightScore) +
      3 * Obs.ent F.pair.p tag / Real.log (1 / ρ) := by
  classical
  have hs := observationScore_le_split F.pair.p F.pair.nonneg F.pair.prob
    F.pair.particle F.pair.right F.pair.time (fun _ => apertureWeight γ b (b + e)) tag
    (Real.log_pos ((one_lt_div hρ).mpr hρ1))
  have hpoint (j : J) : fiberMass F.pair.p tag j *
      observationScore (Obs.condLaw F.pair.p tag j) F.pair.particle F.pair.right F.pair.time
        (fun _ => apertureWeight γ b (b + e)) (Real.log (1 / ρ)) =
      fiberMass F.pair.p tag j * (F.component tag j hρ hρ1).rightScore := by
    by_cases hj : 0 < fiberMass F.pair.p tag j
    · rw [component, dif_pos hj, rightScore_eq_obs]
      rfl
    · rw [F.mass_zero_of_not_pos tag j hj, zero_mul, zero_mul]
  rw [← F.rightScore_eq_obs] at hs
  simpa only [hpoint] using hs

/-- Averaging the exact shifted cap levels costs precisely the entropy
of the actual partition, independently of all cell masses. -/
theorem component_benchmark_mean (F : PhysicalCoherencePair γ ρ b e t L Ω)
    (tag : Ω → J) (hρ : 0 < ρ) (hρ1 : ρ < 1) (β κ : ℝ) :
    (∑ j, fiberMass F.pair.p tag j * ((F.component tag j hρ hρ1).level + β * t + κ)) =
      F.level + β * t + κ + Obs.ent F.pair.p tag / Real.log (1 / ρ) := by
  classical
  have hpoint (j : J) : fiberMass F.pair.p tag j * ((F.component tag j hρ hρ1).level + β * t + κ) =
      fiberMass F.pair.p tag j * (F.level + β * t + κ) +
        (fiberMass F.pair.p tag j * -Real.log (fiberMass F.pair.p tag j)) / Real.log (1 / ρ) := by
    by_cases hj : 0 < fiberMass F.pair.p tag j
    · rw [component, dif_pos hj]
      change _ * ((F.level - _) + β * t + κ) = _
      ring
    · rw [F.mass_zero_of_not_pos tag j hj]
      simp
  simp_rw [hpoint, sum_add_distrib, ← sum_mul, ← sum_div]
  rw [conditional_cell_mass_sum, F.pair.prob, one_mul, tag_entropy_eq_sum]

/-- Both original observation deficits have a controlled mean after one
common angular partition. All classes use the same actual conditional law. -/
theorem component_deficit_budget (F : PhysicalCoherencePair γ ρ b e t L Ω)
    (tag : Ω → J) (hρ : 0 < ρ) (hρ1 : ρ < 1) (β κ : ℝ) :
    (∑ j, fiberMass F.pair.p tag j *
      (((F.component tag j hρ hρ1).level + β * t + κ - (F.component tag j hρ hρ1).leftScore) +
        ((F.component tag j hρ hρ1).level + β * t + κ - (F.component tag j hρ hρ1).rightScore))) ≤
      (F.level + β * t - F.leftScore) + (F.level + β * t - F.rightScore) + 2 * κ +
        8 * Obs.ent F.pair.p tag / Real.log (1 / ρ) := by
  have hl := F.leftScore_le_components tag hρ hρ1
  have hr := F.rightScore_le_components tag hρ hρ1
  have hb := F.component_benchmark_mean tag hρ hρ1 β κ
  have heq : (∑ j, fiberMass F.pair.p tag j *
      (((F.component tag j hρ hρ1).level + β * t + κ - (F.component tag j hρ hρ1).leftScore) +
        ((F.component tag j hρ hρ1).level + β * t + κ - (F.component tag j hρ hρ1).rightScore))) =
      2 * (∑ j, fiberMass F.pair.p tag j * ((F.component tag j hρ hρ1).level + β * t + κ)) -
        (∑ j, fiberMass F.pair.p tag j * (F.component tag j hρ hρ1).leftScore) -
        (∑ j, fiberMass F.pair.p tag j * (F.component tag j hρ hρ1).rightScore) := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  rw [heq, hb]
  linear_combination (norm := ring_nf) hl + hr
  norm_num

end PhysicalCoherencePair

end Submission.Obl.br3_selected_profile_affine_block_laws
