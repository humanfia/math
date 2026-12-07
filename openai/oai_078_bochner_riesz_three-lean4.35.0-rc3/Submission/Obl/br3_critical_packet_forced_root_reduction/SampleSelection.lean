import Submission.Obl.br3_critical_packet_forced_root_reduction.SampleBudget
import Submission.Lib.BR3SampleSelection

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3Homogenization

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Select a numerical tag of substantial CURRENT probability and
small physical deficit. The entire old sample carrier is conditioned;
the tag is never made into an aperture or physical site. -/
theorem exists_large_saturated_sample_tag (x : ExtendedLaw S D Ω)
    {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (tag : Ω → J) {γ β K δ : ℝ} (hell : 0 < S.ℓ) (hδ : 0 < δ)
    (hsat : (x.toTest K).deficit γ β ≤ δ)
    (hcost : (3 / 2 : ℝ) * Real.log (Fintype.card J) ≤ δ * S.ℓ)
    (hupper : ∀ y : ExtendedLaw S D Ω, y.score γ ≤ (K + β * S.t + δ) * S.ℓ) :
    ∃ (j : J) (hj : 0 < x.eventMass (fun ω => tag ω = j)),
      1 / (2 * (Fintype.card J : ℝ)) ≤ x.eventMass (fun ω => tag ω = j) ∧
      ((x.condition (fun ω => tag ω = j) hj).toTest K).deficit γ β ≤ 8 * δ := by
  classical
  let π := fiberMass x.probability tag
  let prob := fun j ω => if tag ω = j then x.probability ω / π j else 0
  let score := fun j => S.scoreNat γ (FiniteObservations.table (prob j) x.site x.label) D
  have hmass (j : J) : π j = x.eventMass (fun ω => tag ω = j) := by
    unfold π fiberMass eventMass
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> rfl
  have hscore (j : J) (hj : 0 < π j) :
      score j = (x.condition (fun ω => tag ω = j) (hmass j ▸ hj)).score γ := by
    have hp : prob j = (x.condition (fun ω => tag ω = j) (hmass j ▸ hj)).probability := by
      funext ω
      dsimp only [prob, condition]
      rw [← hmass j]
    dsimp only [score, score, ExtendedLaw.score, physicalTable]
    rw [hp]
    rfl
  have hπ : ∀ j, 0 ≤ π j := by
    intro j
    unfold π fiberMass
    apply Finset.sum_nonneg
    intro ω _
    split_ifs
    · exact x.nonneg ω
    · exact le_rfl
  have hπtotal : (∑ j, π j) = 1 := by
    simpa only [mul_one, x.total] using fiber_sum_mul x.probability tag (fun _ => (1 : ℝ))
  have hsplit := frozenScore_sample_split_le x.probability x.nonneg x.total
    x.site x.label tag S.mass (fun a => apWeight γ (D a).b (D a).a) S.ℓ
  change x.score γ ≤ (3 / 2 : ℝ) * entropy (tableMeasure x.probability) tag +
    ∑ j, π j * score j at hsplit
  have hent : entropy (tableMeasure x.probability) tag ≤ Real.log (Fintype.card J) :=
    entropy_le_log_card (tableMeasure x.probability) tag
  have hlow : (K + β * S.t) * S.ℓ - δ * S.ℓ ≤ x.score γ := by
    have hh := (le_div_iff₀ hell).mp
      (show K + β * S.t - δ ≤ x.score γ / S.ℓ by
        change K + β * S.t - x.score γ / S.ℓ ≤ δ at hsat
        linarith only [hsat])
    nlinarith only [hh]
  obtain ⟨j, hjmass, hjscore⟩ := Submission.Lib.BR3SampleSelection.exists_large_near_optimal_part
    π score hπ hπtotal (mul_pos hδ hell)
    (fun j hj => by
      rw [hscore j hj]
      nlinarith only [hupper (x.condition (fun ω => tag ω = j) (hmass j ▸ hj))])
    (show (K + β * S.t) * S.ℓ - 2 * (δ * S.ℓ) ≤ ∑ j, π j * score j by
      linarith only [hsplit, hent, hcost, hlow])
  have hJ : 0 < Fintype.card J := by
    by_contra hn
    have hempty : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    letI := hempty
    simp at hπtotal
  have hj : 0 < π j := lt_of_lt_of_le (by positivity) hjmass
  refine ⟨j, hmass j ▸ hj, ?_, ?_⟩
  · simpa only [← hmass j] using hjmass
  · rw [hscore j hj] at hjscore
    have hh := div_le_div_of_nonneg_right hjscore hell.le
    change K + β * S.t - (x.condition (fun ω => tag ω = j) _).score γ / S.ℓ ≤ _
    have heq : ((K + β * S.t) * S.ℓ - 8 * (δ * S.ℓ)) / S.ℓ =
        K + β * S.t - 8 * δ := by field_simp [hell.ne']
    rw [heq] at hh
    linarith only [hh]

end ExtendedLaw

end Submission.Obl.br3_critical_packet_forced_root_reduction
