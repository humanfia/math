import Submission.Obl.br3_packet_preliminary_rate.TableBridge

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators Classical
open Score
open Submission.Lib.BR3Homogenization

variable {O D : Type*} [Fintype O] [Fintype D]
  [MeasurableSpace O] [MeasurableSpace D]
  [MeasurableSingletonClass O] [MeasurableSingletonClass D]

/-- A law carried by uniformly small masses has a uniformly small score.
The aperture alphabet can be arbitrarily large. -/
theorem frozenScore_le_of_mass_bound (p : O → D → ℝ) (hp : ∀ o d, 0 ≤ p o d)
    (hprob : ∑ o, ∑ d, p o d = 1) (m : O → ℝ) (wt : D → ℝ) (ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) {B W : ℝ} (hB : 0 < B)
    (hm : ∀ o d, 0 < p o d → 0 < m o ∧ m o ≤ B)
    (hw : ∀ o d, 0 < p o d → wt d ≤ W) :
    frozenScore p m wt ℓ ≤
      (3 / 2 : ℝ) * Real.log (Fintype.card O) + (3 / 2 : ℝ) * Real.log B + (ℓ / 2) * W := by
  let P : O × D → ℝ := pairTable p
  have hP : ∀ x, 0 ≤ P x := fun x => hp x.1 x.2
  have hPsum : ∑ x, P x = 1 := by simpa [P, pairTable, Fintype.sum_prod_type] using hprob
  letI : IsProbabilityMeasure (tableMeasure P) := tableMeasure_probability P hP hPsum
  have hH := entropy_le_log_card (tableMeasure P) (fun x : O × D => x.1)
  have hC := conditional_le_entropy (tableMeasure P) (X := fun x : O × D => x.1)
    (Y := fun x => x.2) Measurable.of_discrete Measurable.of_discrete
  have hlog : ∑ o, ∑ d, p o d * Real.log (m o) ≤ Real.log B := by
    calc
      _ ≤ ∑ o, ∑ d, p o d * Real.log B := by
        apply Finset.sum_le_sum
        intro o _
        apply Finset.sum_le_sum
        intro d _
        rcases (hp o d).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (hm o d hpos).1 (hm o d hpos).2) hpos.le
      _ = _ := by simp_rw [← Finset.sum_mul]; rw [hprob, one_mul]
  have hweight : ∑ o, ∑ d, p o d * wt d ≤ W := by
    calc
      _ ≤ ∑ o, ∑ d, p o d * W := by
        apply Finset.sum_le_sum
        intro o _
        apply Finset.sum_le_sum
        intro d _
        rcases (hp o d).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hw o d hpos) hpos.le
      _ = _ := by simp_rw [← Finset.sum_mul]; rw [hprob, one_mul]
  have hweight' := mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ ℓ / 2)
  rw [frozenScore_eq_packetScoreNat p hp, packetScoreNat_eq_pairEntropy p hp hprob]
  change entropy (tableMeasure P) (fun x => x.1) +
    (1 / 2 : ℝ) * conditional (tableMeasure P) (fun x => x.1) (fun x => x.2) + _ + _ ≤ _
  linarith

/-- Refining a root aperture by a finite cover tag has only its explicit
conditional entropy cost. -/
theorem root_score_refinement_bound {Ω T : Type*} [Fintype Ω] [Fintype T]
    [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass T]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (X : Ω → O) (Y : Ω → D) (tag : Ω → T) (m : O → ℝ) (wt : D → ℝ) (ℓ R : ℝ)
    (hroot : frozenScore (FiniteObservations.table p X (fun ω => (Y ω, tag ω)))
      m (fun y => wt y.1) ℓ ≤ R) :
    entropy (tableMeasure p) X + (1 / 2 : ℝ) * conditional (tableMeasure p) X Y +
      (3 / 2 : ℝ) * (∑ ω, p ω * Real.log (m (X ω))) +
      (ℓ / 2) * (∑ ω, p ω * wt (Y ω)) ≤ R + (1 / 2 : ℝ) * Real.log (Fintype.card T) := by
  letI : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  have hc := conditional_refinement_cost (tableMeasure p) X Y tag
  rw [frozenScore_jointTable p hp hprob] at hroot
  linarith

end Submission.Obl.br3_packet_preliminary_rate
