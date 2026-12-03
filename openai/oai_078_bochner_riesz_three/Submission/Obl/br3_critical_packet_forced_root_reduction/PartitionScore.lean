/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit 116caa8c40c3b3895dbac33eec601ae26ee85b2c, file Submission/Obl/br3_forced_root_gap_rate_improvement/PartitionScore.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleSplit
import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence
open Submission.Obl.br3_packet_preliminary_rate (frozenScore frozenScore_jointTable)

section Partition

variable {Ω J O D : Type*} [Fintype Ω] [Fintype J] [Fintype O] [Fintype D]
  [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace O] [MeasurableSpace D]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
  [MeasurableSingletonClass O] [MeasurableSingletonClass D]

/-- Every expectation splits along the literal current partition. -/
theorem partition_expectation (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ)
    (q : J → Ω → ℝ)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (f : Ω → ℝ) :
    (∑ j, π j * ∑ ω, q j ω * f ω) = ∑ ω, p ω * f ω := by
  classical
  simp_rw [Finset.mul_sum, ← mul_assoc, ← hjoint]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp

/-- Splitting a physical score retains the entropy of the current full
localizer, and pays only half of the ambiguity of that localizer given the
physical aperture. The tag can carry arbitrary old auxiliary randomness. -/
theorem frozenScore_partition_le
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (X : Ω → O) (Y : Ω → D) (m : O → ℝ) (w : D → ℝ) (ell : ℝ) :
    frozenScore (FiniteObservations.table p X Y) m w ell ≤
      entropy (tableMeasure p) tag +
      (1 / 2 : ℝ) * conditional (tableMeasure p) tag Y +
      ∑ j, π j * frozenScore (FiniteObservations.table (q j) X Y) m w ell := by
  classical
  let μ := tableMeasure p
  letI : IsProbabilityMeasure μ := tableMeasure_probability p hp hprob
  have hHX := entropy_comp_le μ
    (Measurable.of_discrete : Measurable (fun ω => (tag ω, X ω))) Prod.snd
  change entropy μ X ≤ entropy μ (fun ω => (tag ω, X ω)) at hHX
  rw [entropy_partition_joint p tag π q hp hprob hq hqprob hjoint] at hHX
  have hHY := conditional_triangle μ
    (Measurable.of_discrete : Measurable X)
    (Measurable.of_discrete : Measurable tag)
    (Measurable.of_discrete : Measurable Y)
  rw [conditional_partition_average p tag π q hp hprob hq hqprob hjoint] at hHY
  rw [frozenScore_jointTable p hp hprob X Y]
  simp_rw [frozenScore_jointTable (q _) (hq _) (hqprob _), mul_add,
    Finset.sum_add_distrib, mul_left_comm (π _), ← Finset.mul_sum]
  rw [partition_expectation p tag π q hjoint (fun ω => Real.log (m (X ω))),
    partition_expectation p tag π q hjoint (fun ω => w (Y ω))]
  change entropy μ X + _ + _ + _ ≤ entropy μ tag + _ + _
  linarith

/-- Normalized full-sample conditional laws can always be chosen with the
sharp partition score bound. Zero-mass tags have harmless normalized laws. -/
theorem exists_score_partition
    (p : Ω → ℝ) (tag : Ω → J)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (X : Ω → O) (Y : Ω → D) (m : O → ℝ) (w : D → ℝ) (ell : ℝ) :
    ∃ q : J → Ω → ℝ,
      (∀ j ω, 0 ≤ q j ω) ∧ (∀ j, ∑ ω, q j ω = 1) ∧
      (∀ ω j, (if tag ω = j then p ω else 0) = fiberMass p tag j * q j ω) ∧
      frozenScore (FiniteObservations.table p X Y) m w ell ≤
        entropy (tableMeasure p) tag +
        (1 / 2 : ℝ) * conditional (tableMeasure p) tag Y +
        ∑ j, fiberMass p tag j *
          frozenScore (FiniteObservations.table (q j) X Y) m w ell := by
  obtain ⟨q, hq, hqprob, hjoint⟩ := exists_normalized_partition_laws p tag hp hprob
  exact ⟨q, hq, hqprob, hjoint,
    frozenScore_partition_le p tag _ q hp hprob hq hqprob hjoint X Y m w ell⟩

/-- Adding a finite numerical winner tag to a geometric localizer pays
only its fixed alphabet; the geometric ambiguity is still measured on the
current sample law. -/
theorem conditional_augmented_tag_le {Z : Type*} [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (geo : Ω → J) (aux : Ω → Z) (Y : Ω → D) {c : ℝ}
    (hgeo : conditional (tableMeasure p) geo Y ≤ c) :
    conditional (tableMeasure p) (fun ω => (geo ω, aux ω)) Y ≤
      c + Real.log (Fintype.card Z) := by
  let μ := tableMeasure p
  letI : IsProbabilityMeasure μ := tableMeasure_probability p hp hprob
  have hchain := conditional_chain μ
    (Measurable.of_discrete : Measurable geo)
    (Measurable.of_discrete : Measurable aux)
    (Measurable.of_discrete : Measurable Y)
  have hmono := conditional_monotone μ
    (Measurable.of_discrete : Measurable geo)
    (Measurable.of_discrete : Measurable aux)
    (Measurable.of_discrete : Measurable Y)
  have haux := (conditional_le_entropy μ
    (Measurable.of_discrete : Measurable aux)
    (Measurable.of_discrete : Measurable Y)).trans (entropy_le_log_card μ aux)
  change conditional μ geo Y ≤ c at hgeo
  linarith

/-- A geometric localizer and a finite preprepared winner tag are split
simultaneously. In particular the entropy term is that of their CURRENT
joint marginal, even after further restrictions of the full sample law. -/
theorem frozenScore_augmented_partition_le {Z : Type*} [Fintype Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Ω → ℝ) (geo : Ω → J) (aux : Ω → Z)
    (q : (J × Z) → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if (geo ω, aux ω) = j then p ω else 0) =
      fiberMass p (fun ω => (geo ω, aux ω)) j * q j ω)
    (X : Ω → O) (Y : Ω → D) (m : O → ℝ) (w : D → ℝ) (ell : ℝ)
    {c : ℝ} (hgeo : conditional (tableMeasure p) geo Y ≤ c) :
    frozenScore (FiniteObservations.table p X Y) m w ell ≤
      entropy (tableMeasure p) (fun ω => (geo ω, aux ω)) +
      ∑ j, fiberMass p (fun ω => (geo ω, aux ω)) j *
        frozenScore (FiniteObservations.table (q j) X Y) m w ell +
      (1 / 2 : ℝ) * (c + Real.log (Fintype.card Z)) := by
  have hs := frozenScore_partition_le p (fun ω => (geo ω, aux ω))
    (fiberMass p (fun ω => (geo ω, aux ω))) q hp hprob hq hqprob
    (by
      intro ω j
      by_cases he : (geo ω, aux ω) = j
      · simpa only [if_pos he] using hjoint ω j
      · simpa only [if_neg he] using hjoint ω j) X Y m w ell
  have hc := conditional_augmented_tag_le p hp hprob geo aux Y hgeo
  linarith

end Partition

end Submission.Obl.br3_critical_packet_forced_root_reduction
