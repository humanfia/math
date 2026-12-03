/-
Adapted from this LOT tree, obligation o149, session x0543, branch x0543,
commit 116caa8c40c3b3895dbac33eec601ae26ee85b2c, file Submission/Obl/br3_forced_root_gap_rate_improvement/ScoreTransfer.lean.
Earlier attribution, if present, is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.PartitionScore
import Submission.Obl.br3_critical_packet_forced_root_reduction.MassEntropy
import Submission.Lib.BR3ApertureCoherence.CommonInformation
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence
open Submission.Obl.br3_packet_preliminary_rate (frozenScore frozenScore_jointTable)

section Transfer

variable {Ω O D O' D' : Type*}
  [Fintype Ω] [Fintype O] [Fintype D] [Fintype O'] [Fintype D']
  [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSpace D]
  [MeasurableSpace O'] [MeasurableSpace D']
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass O]
  [MeasurableSingletonClass D] [MeasurableSingletonClass O'] [MeasurableSingletonClass D']

/-- A literal change of physical coordinates and aperture cover acts on the
FULL current sample law. It pays only the displayed pointwise mass/weight
losses and the actual cover ambiguity. -/
theorem frozenScore_sample_transfer_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x : Ω → O) (d : Ω → D) (x' : Ω → O') (d' : Ω → D')
    (recover : O' → O)
    (hrecover : ∀ ω, 0 < p ω → recover (x' ω) = x ω)
    (mass : O → ℝ) (mass' : O' → ℝ) (weight : D → ℝ) (weight' : D' → ℝ)
    {ell C c ambiguity : ℝ} (hell : 0 ≤ ell) (hC : 0 < C)
    (hmass : ∀ ω, 0 < p ω →
      0 < mass (x ω) ∧ mass (x ω) ≤ C * mass' (x' ω))
    (hweight : ∀ ω, 0 < p ω → weight (d ω) ≤ weight' (d' ω) + c)
    (hcover : conditional (tableMeasure p) d' d ≤ ambiguity) :
    frozenScore (FiniteObservations.table p x d) mass weight ell ≤
      frozenScore (FiniteObservations.table p x' d') mass' weight' ell +
        (3 / 2 : ℝ) * Real.log C + (ell / 2) * c + (1 / 2 : ℝ) * ambiguity := by
  let μ := tableMeasure p
  letI : IsProbabilityMeasure μ := tableMeasure_probability p hp hprob
  have hrec : x =ᵐ[μ] fun ω => recover (x' ω) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp]
      with ω hω
    exact (hrecover ω hω).symm
  have hH : entropy μ x ≤ entropy μ x' := by
    rw [entropy_congr_ae μ hrec]
    exact entropy_comp_le μ (Measurable.of_discrete : Measurable x') recover
  have hcond := conditional_triangle μ
    (Measurable.of_discrete : Measurable x)
    (Measurable.of_discrete : Measurable d')
    (Measurable.of_discrete : Measurable d)
  have hproc := conditional_recover_le μ x x' (fun ω => (d' ω, d ω))
    (Measurable.of_discrete : Measurable x')
    Measurable.of_discrete recover hrec
  have hdrop : conditional μ x' (fun ω => (d' ω, d ω)) ≤ conditional μ x' d' := by
    have hm := conditional_monotone μ
      (Measurable.of_discrete : Measurable x')
      (Measurable.of_discrete : Measurable d)
      (Measurable.of_discrete : Measurable d')
    have hswap := conditional_comp_injective μ
      (Measurable.of_discrete : Measurable x')
      (Measurable.of_discrete : Measurable (fun ω => (d' ω, d ω)))
      Prod.swap Prod.swap_injective
    change conditional μ x' (fun ω => (d ω, d' ω)) =
      conditional μ x' (fun ω => (d' ω, d ω)) at hswap
    rw [hswap] at hm
    exact hm
  have hmass' (ω : Ω) (hω : 0 < p ω) : 0 < mass' (x' ω) :=
    pos_of_mul_pos_right ((hmass ω hω).1.trans_le (hmass ω hω).2) hC.le
  have hlog :
      (∑ ω, p ω * Real.log (mass (x ω))) ≤
        (∑ ω, p ω * Real.log (mass' (x' ω))) + Real.log C := by
    have hs := MassEntropy.log_mass_le p (fun ω => mass (x ω))
      (fun ω => C * mass' (x' ω)) hp
      (fun ω hω => (hmass ω hω).1) (fun ω hω => (hmass ω hω).2)
    have hsum : (∑ ω, p ω * Real.log (C * mass' (x' ω))) =
        (∑ ω, p ω * Real.log (mass' (x' ω))) + Real.log C := by
      calc
        _ = ∑ ω, (p ω * Real.log (mass' (x' ω)) + p ω * Real.log C) := by
          apply Finset.sum_congr rfl
          intro ω _
          rcases (hp ω).eq_or_lt with hz | hω
          · simp [← hz]
          · rw [Real.log_mul hC.ne' (hmass' ω hω).ne']
            ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hprob, one_mul]
    exact hs.trans_eq hsum
  have hwt : (∑ ω, p ω * weight (d ω)) ≤
      (∑ ω, p ω * weight' (d' ω)) + c := by
    have hs : (∑ ω, p ω * weight (d ω)) ≤
        ∑ ω, p ω * (weight' (d' ω) + c) := by
      apply Finset.sum_le_sum
      intro ω _
      rcases (hp ω).eq_or_lt with hz | hω
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (hweight ω hω) hω.le
    simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob, one_mul] using hs
  have hwt' := mul_le_mul_of_nonneg_left hwt (div_nonneg hell (by norm_num : (0 : ℝ) ≤ 2))
  rw [frozenScore_jointTable p hp hprob x d, frozenScore_jointTable p hp hprob x' d']
  change conditional μ d' d ≤ ambiguity at hcover
  change entropy μ x + _ + _ + _ ≤ entropy μ x' + _ + _ + _ + _ + _ + _
  linarith

/-- A finite literal aperture cover supplies its ambiguity cost on the
actual current law, including all stochastic incoming labels. -/
theorem frozenScore_sample_cover_transfer_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (x : Ω → O) (d : Ω → D) (x' : Ω → O') (d' : Ω → D')
    (recover : O' → O)
    (hrecover : ∀ ω, 0 < p ω → recover (x' ω) = x ω)
    {N : ℕ} (code : Ω → Fin N) (decode : D → Fin N → D')
    (hdecode : ∀ ω, 0 < p ω → decode (d ω) (code ω) = d' ω)
    (mass : O → ℝ) (mass' : O' → ℝ) (weight : D → ℝ) (weight' : D' → ℝ)
    {ell C c : ℝ} (hell : 0 ≤ ell) (hC : 0 < C)
    (hmass : ∀ ω, 0 < p ω →
      0 < mass (x ω) ∧ mass (x ω) ≤ C * mass' (x' ω))
    (hweight : ∀ ω, 0 < p ω → weight (d ω) ≤ weight' (d' ω) + c) :
    frozenScore (FiniteObservations.table p x d) mass weight ell ≤
      frozenScore (FiniteObservations.table p x' d') mass' weight' ell +
        (3 / 2 : ℝ) * Real.log C + (ell / 2) * c + (1 / 2 : ℝ) * Real.log N := by
  letI : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  apply frozenScore_sample_transfer_le p hp hprob x d x' d' recover hrecover
    mass mass' weight weight' hell hC hmass hweight
  apply conditional_le_log_card_of_ae_code (tableMeasure p) code
    Measurable.of_discrete Measurable.of_discrete decode
  filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
  exact hdecode ω hω

end Transfer

end Submission.Obl.br3_critical_packet_forced_root_reduction
