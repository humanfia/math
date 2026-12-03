import Submission.Obl.br3_packet_preliminary_rate.Bridge
import Submission.Lib.BR3Homogenization.FiniteObservations
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3PacketFinite.CoarseLabels

set_option linter.unusedSectionVars false

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical
open Score
open Submission.Lib.BR3Homogenization

variable {Ω I D : Type*} [Fintype Ω] [Fintype I] [Fintype D]

/-- The score in the exact convention of the frozen theorem. -/
noncomputable def frozenScore (p : I → D → ℝ) (m : I → ℝ) (wt : D → ℝ) (ℓ : ℝ) : ℝ :=
  (∑ i, Real.negMulLog (∑ d, p i d)) +
    (1 / 2 : ℝ) * (∑ i, ∑ d, p i d * Real.log ((∑ j, p j d) / p i d)) +
    (3 / 2 : ℝ) * (∑ i, ∑ d, p i d * Real.log (m i)) +
    (ℓ / 2) * (∑ i, ∑ d, p i d * wt d)

theorem frozenScore_eq_packetScoreNat (p : I → D → ℝ) (hp : ∀ i d, 0 ≤ p i d)
    (m : I → ℝ) (wt : D → ℝ) (ℓ : ℝ) :
    frozenScore p m wt ℓ = packetScoreNat p m wt ℓ := by
  have hobs : obsLogSum p m =
      (∑ i, Real.negMulLog (∑ d, p i d)) + ∑ i, ∑ d, p i d * Real.log (m i) := by
    unfold obsLogSum rowMass
    simp only [Real.negMulLog_eq_neg, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  have hcond : condLogSum p m =
      (∑ i, ∑ d, p i d * Real.log ((∑ j, p j d) / p i d)) +
        ∑ i, ∑ d, p i d * Real.log (m i) := by
    unfold condLogSum colMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rcases (hp i d).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hc : 0 < ∑ j, p j d := hpos.trans_le
        (Finset.single_le_sum (fun j _ => hp j d) (Finset.mem_univ i))
      rw [Real.log_div hpos.ne' hc.ne', Real.log_div hc.ne' hpos.ne']
      ring
  unfold frozenScore packetScoreNat
  rw [hobs, hcond]
  ring

section Measures

variable [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace D]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass I] [MeasurableSingletonClass D]

theorem tableMeasure_fiberMass (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → I) :
    tableMeasure (fiberMass p X) = (tableMeasure p).map X := by
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton i),
    tableMeasure_apply _ (fiberMass_nonneg p hp X), tableMeasure_apply p hp]
  congr 1
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rfl

theorem entropy_jointTable (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → I) (Y : Ω → D) {S : Type*} [MeasurableSpace S] (f : I × D → S) :
    entropy (tableMeasure (pairTable (FiniteObservations.table p X Y))) f =
      entropy (tableMeasure p) (fun ω => f (X ω, Y ω)) := by
  have htable : pairTable (FiniteObservations.table p X Y) = fiberMass p (fun ω => (X ω, Y ω)) := rfl
  unfold entropy
  rw [htable, tableMeasure_fiberMass p hp, Measure.map_map Measurable.of_discrete
    Measurable.of_discrete]
  rfl

/-- The score of a joint marginal, expressed on the original sample space. -/
theorem frozenScore_jointTable (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → I) (Y : Ω → D)
    (m : I → ℝ) (wt : D → ℝ) (ℓ : ℝ) :
    frozenScore (FiniteObservations.table p X Y) m wt ℓ =
      entropy (tableMeasure p) X + (1 / 2 : ℝ) * conditional (tableMeasure p) X Y +
      (3 / 2 : ℝ) * (∑ ω, p ω * Real.log (m (X ω))) +
      (ℓ / 2) * (∑ ω, p ω * wt (Y ω)) := by
  rw [frozenScore_eq_packetScoreNat _ (FiniteObservations.table_nonneg hp X Y),
    packetScoreNat_eq_pairEntropy _ (FiniteObservations.table_nonneg hp X Y)
      (by rw [FiniteObservations.table_total, hsum])]
  unfold conditional
  rw [entropy_jointTable p hp X Y Prod.fst,
    entropy_jointTable p hp X Y (fun x => (x.1, x.2)),
    entropy_jointTable p hp X Y Prod.snd,
    FiniteObservations.table_expectation p X Y (fun i _ => Real.log (m i)),
    FiniteObservations.table_expectation p X Y (fun _ d => wt d)]

/-- A finite extra cap label costs at most one half of its log cardinality. -/
theorem conditional_refinement_cost {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → I) (Y : Ω → D) (tag : Ω → T) :
    conditional μ X Y ≤ conditional μ X (fun ω => (Y ω, tag ω)) +
      Real.log (Fintype.card T) := by
  have h := conditional_triangle μ (X := X) (P := tag) (Z := Y)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have htag := (conditional_le_entropy μ (X := tag) (Y := Y)
    Measurable.of_discrete Measurable.of_discrete).trans (entropy_le_log_card μ tag)
  have hswap := conditional_comp_injective μ (X := X)
    (Y := fun ω => (tag ω, Y ω)) Measurable.of_discrete Measurable.of_discrete
    Prod.swap Prod.swap_injective
  change conditional μ X (fun ω => (Y ω, tag ω)) =
    conditional μ X (fun ω => (tag ω, Y ω)) at hswap
  linarith

end Measures

end Submission.Obl.br3_packet_preliminary_rate
