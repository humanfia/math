import Submission.Obl.br3_forced_root_gap_rate_improvement.MassEntropy
import Submission.Lib.BR3PacketScore.Pushforward

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore

/-- Pushing a finite probability law through a label preserves expectations
of every function of that label, including zero-mass labels. -/
theorem sum_pushTable_mul {Ω Z : Type*} [Fintype Ω] [Fintype Z] [DecidableEq Z]
    (p : Ω → ℝ) (label : Ω → Z) (f : Z → ℝ) :
    (∑ z, pushTable p label z * f z) = ∑ ω, p ω * f (label ω) := by
  unfold pushTable
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (label ω)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

/-- Aggregating an actual physical mass in two stages is exactly its
aggregation along the composed label. -/
theorem coarsenMass_comp {O Z Q : Type*} [Fintype O] [Fintype Z] [Fintype Q]
    [DecidableEq Z] [DecidableEq Q] (fine : O → Z) (query : Z → Q) (mass : O → ℝ) :
    coarsenMass query (coarsenMass fine mass) = coarsenMass (query ∘ fine) mass := by
  funext q
  simp only [coarsenMass, Finset.sum_filter]
  calc
    _ = ∑ z, ∑ o, if query z = q then (if fine o = z then mass o else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : query z = q <;> simp [hz]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro o _
      rw [Finset.sum_eq_single (fine o)]
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · simp

/-- Conditional mass log-sum for an arbitrary label of the full sample.
The prescribed masses are masses of whole physical label fibers, rather
than sample probabilities or masses of individual sampled sites. -/
theorem conditional_coarsened_log_mass_le {Ω Z Q : Type*}
    [Fintype Ω] [Fintype Z] [Fintype Q] [DecidableEq Z] [DecidableEq Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (label : Ω → Z) (query : Z → Q) (mass : Z → ℝ) (bound : Q → ℝ)
    (hm : ∀ z, 0 ≤ mass z) (hpos : ∀ ω, 0 < p ω → 0 < mass (label ω))
    (hagg : ∀ q, coarsenMass query mass q ≤ bound q) :
    conditional (tableMeasure p) label (query ∘ label) +
        ∑ ω, p ω * Real.log (mass (label ω)) ≤
      ∑ ω, p ω * Real.log (bound (query (label ω))) := by
  have hpos' (z : Z) (hz : 0 < pushTable p label z) : 0 < mass z := by
    obtain ⟨ω, _, hω⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun ω _ => show 0 ≤ if label ω = z then p ω else 0 by
        split_ifs <;> simp [hp ω])).mp hz
    split_ifs at hω with he
    · rw [← he]
      exact hpos ω hω
    · exact False.elim (lt_irrefl _ hω)
  have h := MassEntropy.conditional_log_mass_le (pushTable p label) mass query bound
    (pushTable_nonneg hp label) (by rw [pushTable_sum, hsum]) hm hpos' hagg
  rw [← conditional_comp_push p hp label id query Measurable.of_discrete Measurable.of_discrete,
    sum_pushTable_mul p label (fun z => Real.log (mass z)),
    sum_pushTable_mul p label (fun z => Real.log (bound (query z)))] at h
  exact h

end Submission.Obl.br3_forced_root_gap_rate_improvement
