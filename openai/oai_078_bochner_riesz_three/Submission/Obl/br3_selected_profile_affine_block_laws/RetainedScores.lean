/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RetainedScores.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SimultaneousSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalMixture
import Submission.Obl.br3_isotropic_uniform_rate_gap.Tables

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Weighted finite scores on an actual joint sample space. The weight
may depend on the sample, as happens before shape selection. -/
noncomputable def observationScore {Ω T J C : Type*} [Fintype Ω]
    [DecidableEq T] [DecidableEq J] [DecidableEq C]
    (p : Ω → ℝ) (particle : Ω → T) (label : Ω → J) (time : Ω → C)
    (weight : Ω → ℝ) (ell : ℝ) : ℝ :=
  (∑ ω, p ω * weight ω) + Obs.score p particle label time / ell

theorem sum_fiberMass_mul_all {Ω Q : Type*} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    (p : Ω → ℝ) (tag : Ω → Q) (f : Q → ℝ) :
    (∑ q, fiberMass p tag q * f q) = ∑ ω, p ω * f (tag ω) := by
  classical
  unfold fiberMass
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem tag_entropy_eq_sum {Ω Q : Type*} [Fintype Ω] [Fintype Q] [DecidableEq Q]
    (p : Ω → ℝ) (tag : Ω → Q) :
    (∑ q, fiberMass p tag q * -Real.log (fiberMass p tag q)) = Obs.ent p tag :=
  sum_fiberMass_mul_all p tag _

/-- Splitting any retained observation along the same tag costs only the
entropy of that tag. Every score here uses the actual conditional law. -/
theorem observationScore_le_split {Ω T J C Q : Type*} [Fintype Ω] [Fintype Q]
    [DecidableEq T] [DecidableEq J] [DecidableEq C] [DecidableEq Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → T) (label : Ω → J) (time : Ω → C)
    (weight : Ω → ℝ) (tag : Ω → Q) {ell : ℝ} (hell : 0 < ell) :
    observationScore p particle label time weight ell ≤
      (∑ q, fiberMass p tag q *
        observationScore (Obs.condLaw p tag q) particle label time weight ell) +
      3 * Obs.ent p tag / ell := by
  classical
  have hweight : (∑ q, fiberMass p tag q *
      (∑ ω, Obs.condLaw p tag q ω * weight ω)) = ∑ ω, p ω * weight ω := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    simp_rw [← mul_assoc]
    rw [← sum_mul, conditional_law_mixture p hp tag ω]
  have hscore := Obs.score_le_split hp hp1 particle label time tag
  have heq : (∑ q ∈ univ.image tag, fiberMass p tag q *
      Obs.score (Obs.condLaw p tag q) particle label time) =
      ∑ q, fiberMass p tag q * Obs.score (Obs.condLaw p tag q) particle label time := by
    rw [sum_fiberMass_mul, sum_fiberMass_mul_all]
  rw [heq] at hscore
  have hdiv := div_le_div_of_nonneg_right hscore hell.le
  rw [add_div] at hdiv
  unfold observationScore
  simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  rw [hweight]
  linarith only [hdiv]

/-- A finite family of saturated observations survives one common
conditioning cell, with controlled cell mass. The upper estimates may
use the exact logarithmic cap-level shift of each cell. -/
theorem exists_common_saturated_cell {Ω T C Q I : Type*}
    [Fintype Ω] [Fintype Q] [Fintype I]
    [DecidableEq T] [DecidableEq C] [DecidableEq Q]
    {J : I → Type*} [∀ j, DecidableEq (J j)]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → T) (label : ∀ j, Ω → J j) (time : I → Ω → C)
    (weight : I → Ω → ℝ) (tag : Ω → Q) (benchmark : I → ℝ)
    {ell δ κ ε η : ℝ} (hell : 0 < ell) (hε : 0 ≤ ε) (hη : 0 < η)
    (hκε : κ ≤ ε) (hδε : δ + 4 * Obs.ent p tag / ell ≤ ε)
    (hsat : ∀ j, benchmark j - δ ≤ observationScore p particle (label j) (time j) (weight j) ell)
    (hupper : ∀ j q, 0 < fiberMass p tag q →
      observationScore (Obs.condLaw p tag q) particle (label j) (time j) (weight j) ell ≤
        benchmark j - Real.log (fiberMass p tag q) / ell + κ)
    (hsmall : 2 * (Fintype.card I : ℝ) * ε ≤ η / 2) :
    ∃ q, 0 < fiberMass p tag q ∧
      1 / (2 * (Fintype.card Q : ℝ)) ≤ fiberMass p tag q ∧
      ∀ j, benchmark j - Real.log (fiberMass p tag q) / ell - η ≤
        observationScore (Obs.condLaw p tag q) particle (label j) (time j) (weight j) ell := by
  classical
  let mass := fiberMass p tag
  let d : I → Q → ℝ := fun j q => if 0 < mass q then
    benchmark j - Real.log (mass q) / ell -
      observationScore (Obs.condLaw p tag q) particle (label j) (time j) (weight j) ell else 0
  have hmass (q : Q) : 0 ≤ mass q := fiberMass_nonneg p tag hp q
  have hmass1 : ∑ q, mass q = 1 := (conditional_cell_mass_sum p tag).trans hp1
  have hlower (j : I) (q : Q) : -ε ≤ d j q := by
    dsimp only [d]
    split_ifs with hq
    · have hh := hupper j q hq
      change _ ≤ benchmark j - Real.log (mass q) / ell + κ at hh
      linarith only [hh, hκε]
    · linarith only [hε]
  have hmean (j : I) : (∑ q, mass q * d j q) ≤ ε := by
    have hd (q : Q) : mass q * d j q = mass q *
        (benchmark j - Real.log (mass q) / ell -
          observationScore (Obs.condLaw p tag q) particle (label j) (time j) (weight j) ell) := by
      by_cases hq : 0 < mass q
      · simp only [d, ite_eq_left hq]
      · have hz : mass q = 0 := le_antisymm (le_of_not_gt hq) (hmass q)
        simp only [hz, zero_mul]
    simp only [hd, mul_sub, sum_sub_distrib, ← mul_div_assoc, ← sum_div]
    rw [← sum_mul, hmass1, one_mul]
    have hent : (∑ q, mass q * Real.log (mass q)) = -Obs.ent p tag := by
      have hh := tag_entropy_eq_sum p tag
      simpa only [mass, mul_neg, sum_neg_distrib, neg_eq_iff_eq_neg] using hh
    rw [hent]
    have hsplit := observationScore_le_split p hp hp1 particle (label j) (time j) (weight j) tag hell
    dsimp only [mass] at ⊢
    simp only [mul_div_assoc, neg_div] at hδε hsplit ⊢
    linarith only [hsplit, hsat j, hδε]
  obtain ⟨q, hq, hqmass, hqall⟩ := exists_typical_deficit_cell mass hmass hmass1 d
    hε hη hlower hmean hsmall
  refine ⟨q, hq, hqmass, ?_⟩
  intro j
  have hh := hqall j
  dsimp only [d] at hh
  rw [ite_eq_left hq] at hh
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
