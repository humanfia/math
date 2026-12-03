import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LogSum

/-!
# Conditional entropies on the support and coded lists

* `conditional_congr_support`: conditional entropies under a finite table depend only on
  the values of the variables at samples of positive probability;
* `conditional_le_log_of_coded_lists`: a variable whose injective code lies in a list of
  at most `K` codes determined by the conditioning variable has conditional entropy at
  most `log K`;
* `conditional_eq_zero_of_function`: a function of the conditioning variable has zero
  conditional entropy.
-/

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

variable {Ω S T I : Type*} [Fintype Ω] [Fintype S] [Fintype T]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Fiber masses at positive samples depend only on the values on the support. -/
theorem fiberMass_congr_support [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X X' : Ω → S)
    (hX : ∀ ω, 0 < p ω → X ω = X' ω) {ω : Ω} (hω : 0 < p ω) :
    fiberMass p X (X ω) = fiberMass p X' (X' ω) := by
  classical
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro v _
  rcases (hp v).eq_or_lt with h0 | hv
  · simp [← h0]
  · rw [hX v hv, hX ω hω]

/-- **Support congruence.** -/
theorem conditional_congr_support (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X X' : Ω → S) (Y Y' : Ω → T) (hX : ∀ ω, 0 < p ω → X ω = X' ω)
    (hY : ∀ ω, 0 < p ω → Y ω = Y' ω) :
    conditional (tableMeasure p) X Y = conditional (tableMeasure p) X' Y' := by
  classical
  rw [conditional_table_eq_sum p hp hsum, conditional_table_eq_sum p hp hsum]
  apply Finset.sum_congr rfl
  intro ω _
  rcases (hp ω).eq_or_lt with h0 | hω
  · simp [← h0]
  · rw [fiberMass_congr_support p hp Y Y' hY hω,
      fiberMass_congr_support p hp (fun v => (X v, Y v)) (fun v => (X' v, Y' v))
        (fun v hv => by rw [hX v hv, hY v hv]) hω]

/-- **Coded lists.** -/
theorem conditional_le_log_of_coded_lists [DecidableEq I] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) (code : S → I)
    (hcode : Function.Injective code) (list : T → Finset I) {K : ℝ}
    (hmem : ∀ ω, 0 < p ω → code (X ω) ∈ list (Y ω)) (hcard : ∀ y, ((list y).card : ℝ) ≤ K) :
    conditional (tableMeasure p) X Y ≤ Real.log K := by
  classical
  apply conditional_le_log_of_lists p hp hsum X Y
    (fun y => Finset.univ.filter (fun s => code s ∈ list y))
  · intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem ω hω⟩
  · intro y
    refine le_trans ?_ (hcard y)
    have : (Finset.univ.filter (fun s => code s ∈ list y)).card ≤ (list y).card := by
      apply Finset.card_le_card_of_injOn code
      · intro s hs
        exact (Finset.mem_filter.mp hs).2
      · intro a _ b _ hab
        exact hcode hab
    exact_mod_cast this

/-- A function of the conditioning variable has zero conditional entropy. -/
theorem conditional_eq_zero_of_function [DecidableEq S] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) (f : T → S)
    (hf : ∀ ω, 0 < p ω → X ω = f (Y ω)) :
    conditional (tableMeasure p) X Y = 0 := by
  classical
  have hμ := tableMeasure_probability p hp hsum
  apply le_antisymm
  · have h := conditional_le_log_of_lists (C := 1) p hp hsum X Y (fun y => {f y})
      (fun ω hω => by rw [Finset.mem_singleton]; exact hf ω hω)
      (fun y => by simp)
    simpa using h
  · exact conditional_nonneg (tableMeasure p) Measurable.of_discrete Measurable.of_discrete

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
