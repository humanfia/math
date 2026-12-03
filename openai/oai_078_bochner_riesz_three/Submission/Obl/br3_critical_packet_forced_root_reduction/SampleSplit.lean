/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit 116caa8c40c3b3895dbac33eec601ae26ee85b2c, file Submission/Obl/br3_forced_root_gap_rate_improvement/SampleSplit.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.ExtendedLaw
import Submission.Lib.BR3PacketScore.LabelSplit

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open MeasureTheory
open Submission.Obl.br3_packet_preliminary_rate (frozenScore frozenScore_jointTable
  frozenScore_eq_packetScoreNat)
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

theorem frozenScore_single_tag
    {O J D : Type*} [Fintype O] [Fintype J] [Fintype D] [DecidableEq J]
    (p : O → D → ℝ) (m : O → ℝ) (w : D → ℝ) (ell : ℝ) (j : J) :
    frozenScore (fun (row : J × O) d => if row.1 = j then p row.2 d else 0)
      (fun row => m row.2) w ell = frozenScore p m w ell := by
  unfold frozenScore
  simp [Fintype.sum_prod_type, Finset.sum_ite_irrel, apply_ite, ite_mul]

theorem sample_tag_mass
    {Ω O J D : Type*} [Fintype Ω] [Fintype O] [Fintype J] [Fintype D]
    [DecidableEq J] (p : Ω → ℝ) (X : Ω → O) (Y : Ω → D) (tag : Ω → J) (j : J) :
    tagMass (FiniteObservations.table p (fun ω => (tag ω, X ω)) Y) (fun row _ => row.1) j =
      fiberMass p tag j := by
  unfold tagMass
  rw [FiniteObservations.table_event]
  simp only [fiberMass]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : tag ω = j <;> simp [h]

theorem sample_tagTable
    {Ω O J D : Type*} [Fintype Ω] [Fintype O] [Fintype J] [Fintype D]
    [DecidableEq J] (p : Ω → ℝ) (X : Ω → O) (Y : Ω → D) (tag : Ω → J) (j : J) :
    tagTable (FiniteObservations.table p (fun ω => (tag ω, X ω)) Y)
      (fun row _ => row.1) j =
      fun row d => if row.1 = j then
        FiniteObservations.table
          (fun ω => if tag ω = j then p ω / fiberMass p tag j else 0) X Y row.2 d
        else 0 := by
  classical
  funext row d
  rcases row with ⟨j', o⟩
  unfold tagTable
  rw [sample_tag_mass]
  by_cases hj : j' = j
  · subst j'
    simp only [ite_true]
    unfold FiniteObservations.table fiberMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases htag : tag ω = j <;> by_cases hX : X ω = o <;> by_cases hY : Y ω = d <;>
      simp [Prod.mk.injEq, htag, hX, hY]
  · simp [hj]

/-- A tag on the sample space may be adjoined temporarily to the observation
for an upper bound. Its physical mass is kept, with no multiplicity factor. -/
theorem frozenScore_le_sample_refinement
    {Ω O J D : Type*} [Fintype Ω] [Fintype O] [Fintype J] [Fintype D]
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace J] [MeasurableSpace D]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass O]
    [MeasurableSingletonClass J] [MeasurableSingletonClass D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → O) (Y : Ω → D) (tag : Ω → J) (m : O → ℝ) (w : D → ℝ) (ell : ℝ) :
    frozenScore (FiniteObservations.table p X Y) m w ell ≤
      frozenScore (FiniteObservations.table p (fun ω => (tag ω, X ω)) Y)
        (fun row => m row.2) w ell := by
  let μ := tableMeasure p
  letI : IsProbabilityMeasure μ := tableMeasure_probability p hp hsum
  have hH : entropy μ X ≤ entropy μ (fun ω => (tag ω, X ω)) := by
    simpa only [Function.comp_def] using entropy_comp_le μ
      (Measurable.of_discrete : Measurable (fun ω => (tag ω, X ω))) Prod.snd
  have hchain := conditional_chain μ
    (Measurable.of_discrete : Measurable tag)
    (Measurable.of_discrete : Measurable X) (Measurable.of_discrete : Measurable Y)
  have hnonneg := conditional_nonneg μ (Measurable.of_discrete : Measurable tag)
    (Measurable.of_discrete : Measurable (fun ω => (X ω, Y ω)))
  rw [frozenScore_jointTable p hp hsum X Y,
    frozenScore_jointTable p hp hsum (fun ω => (tag ω, X ω)) Y]
  change entropy μ X + _ + _ + _ ≤ entropy μ (fun ω => (tag ω, X ω)) + _ + _ + _
  linarith

/-- Splitting by an arbitrary stochastic sample tag costs at most three
halves of its actual entropy. Conditional scores are on the original physical
observation/aperture pushforwards, even for zero-mass tag values. -/
theorem frozenScore_sample_split_le
    {Ω O J D : Type*} [Fintype Ω] [Fintype O] [Fintype J] [Fintype D] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace J] [MeasurableSpace D]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass O]
    [MeasurableSingletonClass J] [MeasurableSingletonClass D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → O) (Y : Ω → D) (tag : Ω → J) (m : O → ℝ) (w : D → ℝ) (ell : ℝ) :
    frozenScore (FiniteObservations.table p X Y) m w ell ≤
      (3 / 2 : ℝ) * entropy (tableMeasure p) tag +
      ∑ j, fiberMass p tag j * frozenScore (FiniteObservations.table
        (fun ω => if tag ω = j then p ω / fiberMass p tag j else 0) X Y) m w ell := by
  classical
  let q := FiniteObservations.table p (fun ω => (tag ω, X ω)) Y
  let B := fun (row : J × O) (_ : D) => row.1
  have hq := FiniteObservations.table_nonneg hp (fun ω => (tag ω, X ω)) Y
  have hqsum : (∑ row, ∑ d, q row d) = 1 := by
    rw [FiniteObservations.table_total, hsum]
  have hcond (j : J) : ∀ row d, 0 ≤ tagTable q B j row d := by
    intro row d
    unfold tagTable
    split_ifs
    · exact div_nonneg (hq _ _) (tagMass_nonneg hq j)
    · exact le_rfl
  have hcond_score (j : J) :
      packetScoreNat (tagTable q B j) (fun row => m row.2) w ell =
        frozenScore (FiniteObservations.table
          (fun ω => if tag ω = j then p ω / fiberMass p tag j else 0) X Y) m w ell := by
    rw [← frozenScore_eq_packetScoreNat _ (hcond j)]
    rw [show tagTable q B j = _ from sample_tagTable p X Y tag j]
    exact frozenScore_single_tag _ m w ell j
  have hentropy : tagEntropy q B = entropy (tableMeasure p) tag := by
    unfold tagEntropy
    simp_rw [show ∀ j, tagMass q B j = fiberMass p tag j from sample_tag_mass p X Y tag]
    rw [entropy_table_expectation p hp hsum tag, ← fiber_sum_mul p tag
      (fun j => Real.log (fiberMass p tag j))]
  have hsplit := packetScoreNat_le_tag_split (p := q) (B := B) hq hqsum
    (fun row => m row.2) w ell
  rw [← frozenScore_eq_packetScoreNat q hq] at hsplit
  change frozenScore q (fun row => m row.2) w ell ≤
    (3 / 2 : ℝ) * tagEntropy q B +
      ∑ j, tagMass q B j * packetScoreNat (tagTable q B j) (fun row => m row.2) w ell at hsplit
  simp_rw [hcond_score] at hsplit
  rw [hentropy] at hsplit
  simp_rw [show ∀ j, tagMass q B j = fiberMass p tag j from sample_tag_mass p X Y tag] at hsplit
  exact (frozenScore_le_sample_refinement p hp hsum X Y tag m w ell).trans hsplit

end Submission.Obl.br3_critical_packet_forced_root_reduction
