/-
Adapted from: here:o016

Explicit assigned-cap tables and retained numerical class scores.
-/

import Submission.Lib.BR3PacketClasses.AssignedScore
import Submission.Lib.BR3PacketClasses.Classes

namespace Submission.Lib.BR3PacketClasses.NumericalClasses

open Finset
open scoped BigOperators Classical

/-- A literal retained numerical class produces an explicit uniform
assigned-cap score table. Its exact source marginal is kept for credit. -/
theorem exists_retained_assigned_score {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
    {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
    {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
    {wt : MassIndex F xi → K → ℝ}
    (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (he : 0 < e) (he1 : e < 1) (hE : 0 < E) (hxi : 0 < xi)
    (q : MassIndex F xi × MaximumIndex B W xi) (ret : Finset I)
    (hret : ret ⊆ C.wholeClass q) (hne : ret.Nonempty) :
    ∃ (n : ℕ) (caps : Fin n → K) (p : I → Fin n → ℝ),
      Function.Injective caps ∧
      (∀ i l, p i l=assignedTable ret (C.greedy q.1).assign caps i l) ∧
      (∀ i l, 0 ≤ p i l) ∧ (∑ i, ∑ l, p i l)=1 ∧
      (∀ i, (∑ l, p i l)=if i ∈ ret then 1/(ret.card : ℝ) else 0) ∧
      (∀ i l, 0 < p i l → caps l ∈ menu q.1 ∧ i ∈ cap q.1 (caps l)) ∧
      Real.log ((C.wholeClass q).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi q.1)+
          ((q.2.val : ℝ)*xi)*Real.log (1/e)/2-
          (3/2 : ℝ)*Real.log (((C.wholeClass q).card : ℝ)/ret.card) ≤
        Submission.Lib.BR3PacketScore.packetScoreNat p a (fun l => wt q.1 (caps l)) (Real.log (1/e))+
          xi*Real.log (1/e)/2 := by
  classical
  let assign := (C.greedy q.1).assign
  let whole := C.wholeClass q
  let img := whole.image assign
  let caps : Fin img.card → K := fun l => (img.equivFin.symm l).val
  have hinj : Function.Injective caps := fun x y h => img.equivFin.symm.injective (Subtype.ext h)
  have hcov : ∀ i ∈ whole, ∃ l, caps l=assign i := by
    intro i hi
    refine ⟨img.equivFin ⟨assign i,mem_image_of_mem assign hi⟩,?_⟩
    exact congrArg Subtype.val (img.equivFin.symm_apply_apply _)
  have hmp (i : I) (hi : i ∈ whole) : i ∈ massPopulation pop a e E F xi q.1 := by
    change i ∈ C.wholeClass q at hi
    rw [C.wholeClass_eq hxi q] at hi
    exact (mem_filter.mp hi).1
  have hcap (l : Fin img.card) (hl : (ret.filter (fun i => assign i=caps l)).Nonempty) :
      ((q.2.val : ℝ)*xi)*Real.log (1/e)-xi*Real.log (1/e) ≤
        Real.log ((whole.filter (fun i => assign i=caps l)).card : ℝ)+Real.log (1/e)*wt q.1 (caps l) := by
    obtain ⟨i,hi⟩ := hl
    obtain ⟨hir,hiE⟩ := mem_filter.mp hi
    have hiw := hret hir
    have hfull := C.wholeClass_assigned_fiber hxi q i hiw
    have hfib : whole.filter (fun j => assign j=assign i)=
        (massPopulation pop a e E F xi q.1).filter (fun j => assign j=assign i) := by
      ext j
      constructor
      · intro hj
        exact mem_filter.mpr ⟨hmp j (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
      · intro hj
        exact mem_filter.mpr ⟨hfull.1 hj,(mem_filter.mp hj).2⟩
    have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
    rw [← hiE,hfib]
    have hh := (lt_div_iff₀ hell).mp hfull.2
    change ((q.2.val : ℝ)*xi-xi-wt q.1 (assign i))*Real.log (1/e) <
      Real.log (((massPopulation pop a e E F xi q.1).filter
        (fun j => assign j=assign i)).card : ℝ) at hh
    nlinarith
  let p := assignedTable ret assign caps
  have hs := assignedTable_retained_score whole ret assign caps hinj hcov hret hne a
    (fun l => wt q.1 (caps l)) (binMass_pos he hE q.1)
    (fun i hi => (C.wholeClass_mass q i (hret hi)).1) hcap
  refine ⟨img.card,caps,p,hinj,fun _ _ => rfl,assignedTable_nonneg ret assign caps,
    assignedTable_probability hinj (fun i hi => hcov i (hret hi)) hne,?_,?_,hs⟩
  · intro i
    simpa only [mul_one] using assignedTable_row hinj (fun i hi => hcov i (hret hi)) i (fun _ => (1 : ℝ))
  · intro i l hil
    have hi : i ∈ ret ∧ assign i=caps l := by
      dsimp only [p,assignedTable] at hil
      split_ifs at hil with hm
      · exact hm
      · exact (lt_irrefl _ hil).elim
    have hc := (C.greedy q.1).assigned i (hmp i (hret hi.1))
    simpa only [assign,hi.2] using hc

end Submission.Lib.BR3PacketClasses.NumericalClasses
