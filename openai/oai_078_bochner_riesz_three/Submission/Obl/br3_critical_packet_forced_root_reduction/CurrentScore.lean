/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit 116caa8c40c3b3895dbac33eec601ae26ee85b2c, file Submission/Obl/br3_forced_root_gap_rate_improvement/CurrentScore.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.ScoreTransfer
import Submission.Obl.br3_critical_packet_forced_root_reduction.PreparedWinner

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_packet_preliminary_rate (frozenScore)

section Current

variable {Ω O D J : Type*} [Fintype Ω] [Fintype O] [Fintype D] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace D] [MeasurableSpace J]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass O]
  [MeasurableSingletonClass D] [MeasurableSingletonClass J]
  (LocalObs LocalAp : J → Type*)
  [∀ j, Fintype (LocalObs j)] [∀ j, Fintype (LocalAp j)]
  [∀ j, MeasurableSpace (LocalObs j)] [∀ j, MeasurableSpace (LocalAp j)]
  [∀ j, MeasurableSingletonClass (LocalObs j)] [∀ j, MeasurableSingletonClass (LocalAp j)]

/-- Assemble the actual current local scores from literal coordinate
recovery, pointwise masses, and finite aperture covers. The local systems
may have different site and aperture alphabets, and every conditional law
retains the full old sample space. -/
theorem frozenScore_current_local_scores_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (tag : Ω → J) (laws : J → Ω → ℝ)
    (hlaws : ∀ j ω, 0 ≤ laws j ω) (hlawsprob : ∀ j, ∑ ω, laws j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) =
      fiberMass p tag j * laws j ω)
    (x : Ω → O) (d : Ω → D)
    (x' : ∀ j, Ω → LocalObs j) (d' : ∀ j, Ω → LocalAp j)
    (recover : ∀ j, LocalObs j → O)
    (hrecover : ∀ ω, 0 < p ω → recover (tag ω) (x' (tag ω) ω) = x ω)
    {Ncover : ℕ} (code : J → Ω → Fin Ncover) (decode : ∀ j, D → Fin Ncover → LocalAp j)
    (hdecode : ∀ ω, 0 < p ω → decode (tag ω) (d ω) (code (tag ω) ω) = d' (tag ω) ω)
    (mass : O → ℝ) (mass' : ∀ j, LocalObs j → ℝ)
    (weight : D → ℝ) (weight' : ∀ j, LocalAp j → ℝ)
    {ell C c ambiguity : ℝ} (hell : 0 ≤ ell) (hC : 0 < C)
    (hmass : ∀ ω, 0 < p ω →
      0 < mass (x ω) ∧ mass (x ω) ≤ C * mass' (tag ω) (x' (tag ω) ω))
    (hweight : ∀ ω, 0 < p ω →
      weight (d ω) ≤ weight' (tag ω) (d' (tag ω) ω) + c)
    (htag : conditional (tableMeasure p) tag d ≤ ambiguity) :
    frozenScore (FiniteObservations.table p x d) mass weight ell ≤
      entropy (tableMeasure p) tag +
      (∑ j, fiberMass p tag j * frozenScore
        (FiniteObservations.table (laws j) (x' j) (d' j)) (mass' j) (weight' j) ell) +
      (3 / 2 : ℝ) * Real.log C + (ell / 2) * c +
      (1 / 2 : ℝ) * (ambiguity + Real.log Ncover) := by
  have hpi (j : J) : 0 ≤ fiberMass p tag j :=
    Submission.Lib.BR3Transport.fiberMass_nonneg p tag hp j
  have hpisum : ∑ j, fiberMass p tag j = 1 := by
    have hs := fiber_sum_mul p tag (fun _ => (1 : ℝ))
    simpa only [mul_one, hprob] using hs
  have hlocal (j : J) (hj : 0 < fiberMass p tag j) :
      frozenScore (FiniteObservations.table (laws j) x d) mass weight ell ≤
      frozenScore (FiniteObservations.table (laws j) (x' j) (d' j)) (mass' j) (weight' j) ell +
        (3 / 2 : ℝ) * Real.log C + (ell / 2) * c + (1 / 2 : ℝ) * Real.log Ncover := by
    have hs (ω : Ω) (hω : 0 < laws j ω) : tag ω = j ∧ 0 < p ω :=
      partition_positive_support p tag _ laws hjoint hj hω
    apply frozenScore_sample_cover_transfer_le (laws j) (hlaws j) (hlawsprob j)
      x d (x' j) (d' j) (recover j) ?_ (code j) (decode j) ?_
      mass (mass' j) weight (weight' j) hell hC ?_ ?_
    · intro ω hω
      have hh := hrecover ω (hs ω hω).2
      rw [(hs ω hω).1] at hh
      exact hh
    · intro ω hω
      have hh := hdecode ω (hs ω hω).2
      rw [(hs ω hω).1] at hh
      exact hh
    · intro ω hω
      have hh := hmass ω (hs ω hω).2
      rw [(hs ω hω).1] at hh
      exact hh
    · intro ω hω
      have hh := hweight ω (hs ω hω).2
      rw [(hs ω hω).1] at hh
      exact hh
  have hsum : (∑ j, fiberMass p tag j *
      frozenScore (FiniteObservations.table (laws j) x d) mass weight ell) ≤
      (∑ j, fiberMass p tag j * frozenScore
        (FiniteObservations.table (laws j) (x' j) (d' j)) (mass' j) (weight' j) ell) +
      (3 / 2 : ℝ) * Real.log C + (ell / 2) * c + (1 / 2 : ℝ) * Real.log Ncover := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      show fiberMass p tag j * frozenScore (FiniteObservations.table (laws j) x d) mass weight ell ≤
        fiberMass p tag j * (frozenScore
          (FiniteObservations.table (laws j) (x' j) (d' j)) (mass' j) (weight' j) ell +
          (3 / 2 : ℝ) * Real.log C + (ell / 2) * c + (1 / 2 : ℝ) * Real.log Ncover) from by
        rcases (hpi j).eq_or_lt with hz | hj
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hlocal j hj) hj.le)
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpisum, one_mul] using hs
  have hsplit := frozenScore_partition_le p tag _ laws hp hprob hlaws hlawsprob
    hjoint x d mass weight ell
  linarith

end Current

/-- A fixed relative geometric code and a fixed numerical subclass alphabet
bound the ambiguity of the FULL current localizer, regardless of the total
number of geometric cells. -/
theorem conditional_current_tag_le_of_relative_code
    {Ω G Z D : Type*} [Fintype Ω] [Fintype G] [Fintype Z] [Fintype D]
    [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace Z] [MeasurableSpace D]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass G]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (geo : Ω → G) (aux : Ω → Z) (d : Ω → D)
    {Ngeo : ℕ} (code : Ω → Fin Ngeo) (decode : D → Fin Ngeo → G)
    (hdecode : ∀ ω, 0 < p ω → decode (d ω) (code ω) = geo ω) :
    conditional (tableMeasure p) (fun ω => (geo ω, aux ω)) d ≤
      Real.log Ngeo + Real.log (Fintype.card Z) := by
  letI : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  apply conditional_augmented_tag_le p hp hprob geo aux d
  apply conditional_le_log_card_of_ae_code (tableMeasure p) code
    Measurable.of_discrete Measurable.of_discrete decode
  filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
  exact hdecode ω hω

end Submission.Obl.br3_critical_packet_forced_root_reduction
