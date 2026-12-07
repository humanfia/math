/-
Adapted from: here:o033
-/

import Submission.Lib.BR3PacketFinite.Information
import Submission.Lib.BR3PacketCredit.FaithfulTransport

/-!
The faithful classical score is exactly the entropy expression used in
candidate repayment. This connects the accepted finite transport score to
the accepted measure-entropy API, including repeated times and zero cells.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly.Information

open scoped Classical

variable {I J C X : Type*} [Fintype I] [Fintype J] [Fintype C]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J] [MeasurableSingletonClass C]

theorem entropy_first_of_product_table (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i, ∑ j, p i j = 1) :
    entropy (tableMeasure (fun q : I × J => p q.1 q.2)) Prod.fst =
      BR3Transport.massEntropy (fun i => ∑ j, p i j) := by
  rw [entropy_table (fun q : I × J => p q.1 q.2) (fun q => hp q.1 q.2) (by
    simpa only [Fintype.sum_prod_type] using hsum)]
  simp only [BR3Transport.massEntropy, Real.negMulLog_eq_neg]
  congr 1
  funext i
  congr 2 <;> simp [Fintype.sum_prod_type, Finset.sum_ite_irrel, eq_comm]

/-- The normalized time term uses the conditional entropy of the actual
finite time label, even when several aperture labels have equal time. -/
theorem conditional_time_of_product_table (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i, ∑ j, p i j = 1) (c : J → C) :
    conditional (tableMeasure (fun q : I × J => p q.1 q.2))
      (fun q => c q.2) Prod.fst =
      -(∑ i, ∑ j, p i j * Real.log
        (BR3Transport.fiberMass (p i) c (c j) / ∑ k, p i k)) := by
  let P : I × J → ℝ := fun q => p q.1 q.2
  have hP : ∀ q, 0 ≤ P q := fun q => hp q.1 q.2
  have hPsum : ∑ q, P q = 1 := by simpa [P, Fintype.sum_prod_type] using hsum
  have hfst (i : I) : fiberMass P Prod.fst i = ∑ j, p i j := by
    simp [fiberMass, P, Fintype.sum_prod_type, Finset.sum_ite_irrel, eq_comm]
  have hjoint (i : I) (j : J) :
      fiberMass P (fun q => (c q.2, q.1)) (c j, i) =
        BR3Transport.fiberMass (p i) c (c j) := by
    unfold fiberMass BR3Transport.fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases htime : c k = c j
    · simp [P, htime, Prod.mk.injEq, eq_comm]
    · simp [P, htime, Prod.mk.injEq]
  have hlog (i : I) (j : J) :
      p i j * (Real.log (∑ k, p i k) - Real.log (BR3Transport.fiberMass (p i) c (c j))) =
      -(p i j * Real.log (BR3Transport.fiberMass (p i) c (c j) / ∑ k, p i k)) := by
    rcases (hp i j).eq_or_lt with hij | hij
    · simp [← hij]
    · have hrow : 0 < ∑ k, p i k := hij.trans_le
        (Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j))
      have htime : 0 < BR3Transport.fiberMass (p i) c (c j) := by
        have hpos := fiber_mass_pos (p i) (hp i) c j hij
        simpa only [fiberMass, BR3Transport.fiberMass] using hpos
      rw [Real.log_div htime.ne' hrow.ne']
      ring
  rw [conditional_table_eq_sum P hP hPsum]
  simp only [Fintype.sum_prod_type, hfst, hjoint, P, hlog, Finset.sum_neg_distrib]

/-- Adding the particle entropy to the transport score gives exactly the
faithful classical expression, in the same probability law. -/
theorem transportScore_add_particle_entropy (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∑ i, ∑ j, p i j = 1)
    (e : ℝ) (w : J → ℝ) (c : J → C) :
    let μ := tableMeasure (fun q : I × J => p q.1 q.2)
    BR3Transport.transportScore e w p (fun i => ∑ j, p i j) c +
        BR3Transport.massEntropy (fun i => ∑ j, p i j) / Real.log (1 / e) =
      (∑ i, ∑ j, p i j * w j) +
        (conditional μ Prod.fst Prod.snd +
          2 * conditional μ (fun q => c q.2) Prod.fst) / Real.log (1 / e) := by
  dsimp only
  have hMI := mutual_product_table_eq p hp hsum
  rw [← BR3Transport.tableInformation_eq_sum p hp] at hMI
  have hT := entropy_first_of_product_table p hp hsum
  have hC := conditional_time_of_product_table p hp hsum c
  have hcond : conditional (tableMeasure (fun q : I × J => p q.1 q.2)) Prod.fst Prod.snd =
      entropy (tableMeasure (fun q : I × J => p q.1 q.2)) Prod.fst -
        mutualInformation (tableMeasure (fun q : I × J => p q.1 q.2)) Prod.fst Prod.snd := by
    unfold conditional mutualInformation
    ring
  rw [hcond, hT, hMI, hC]
  unfold BR3Transport.transportScore
  ring

omit [Fintype C] [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace C]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J] [MeasurableSingletonClass C] in
/-- A real-valued time can be encoded by any injective finite alphabet
without changing its score. -/
theorem transportScore_time_comp_injective [DecidableEq X]
    (p : I → J → ℝ) (mu : I → ℝ) (e : ℝ) (w : J → ℝ)
    (c : J → C) (embed : C → X) (hinj : Function.Injective embed) :
    BR3Transport.transportScore e w p mu (embed ∘ c) =
      BR3Transport.transportScore e w p mu c := by
  have hfiber (i : I) (j : J) :
      BR3Transport.fiberMass (p i) (embed ∘ c) ((embed ∘ c) j) =
        BR3Transport.fiberMass (p i) c (c j) := by
    unfold BR3Transport.fiberMass
    apply Finset.sum_congr rfl
    intro k _
    simp only [Function.comp_apply, hinj.eq_iff]
  unfold BR3Transport.transportScore
  simp_rw [hfiber]

end Submission.Lib.BR3PacketAssembly.Information
