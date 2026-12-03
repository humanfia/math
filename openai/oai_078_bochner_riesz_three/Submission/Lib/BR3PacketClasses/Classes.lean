/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/Classes.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.GreedyBins

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical

abbrev MassIndex (F xi : ℝ) := Fin (⌈F/xi⌉₊+1)
abbrev MaximumIndex (B W xi : ℝ) := Fin (⌈(B+W)/xi⌉₊+1)

noncomputable def massPopulation {I : Type*} (pop : Finset I) (a : I → ℝ)
    (e E F xi : ℝ) (k : MassIndex F xi) : Finset I :=
  pop.filter (fun i => massTag F xi e E (a i)=k)

/-- Each coefficient mass bin has its own accepted greedy assignment.
The two recorded labels are numerical; no cap or coarse cell is a tag. -/
structure NumericalClasses {I K : Type*} [DecidableEq I] [DecidableEq K]
    (e E F B W xi : ℝ) (pop : Finset I) (a : I → ℝ)
    (menu : MassIndex F xi → Finset K) (cap : MassIndex F xi → K → Finset I)
    (wt : MassIndex F xi → K → ℝ) where
  greedy : ∀ k, GreedyData (Real.log (1/e)) (menu k) (cap k) (wt k)
    (massPopulation pop a e E F xi k)
  maximum_range : ∀ i ∈ pop,
    0 ≤ (greedy (massTag F xi e E (a i))).value i ∧
      (greedy (massTag F xi e E (a i))).value i ≤ B+W
  coefficient_bin : ∀ i ∈ pop,
    binMass e E xi (massTag F xi e E (a i)) ≤ a i ∧
      a i ≤ e^(-xi)*binMass e E xi (massTag F xi e E (a i))

theorem exists_numerical_classes {I K : Type*} [DecidableEq I] [DecidableEq K] [Nonempty K]
    {e E F B W xi : ℝ} (he : 0 < e) (he1 : e < 1) (hE : 0 < E) (hxi : 0 < xi)
    (pop : Finset I) (a : I → ℝ) (hcount : (pop.card : ℝ) ≤ e^(-B))
    (hmass : ∀ i ∈ pop, e^F*E ≤ a i ∧ a i ≤ E)
    (menu : MassIndex F xi → Finset K) (cap : MassIndex F xi → K → Finset I)
    (wt : MassIndex F xi → K → ℝ)
    (hwt : ∀ k, ∀ l ∈ menu k, 0 ≤ wt k l ∧ wt k l ≤ W)
    (hcover : ∀ k, ∀ i ∈ massPopulation pop a e E F xi k,
      ∃ l ∈ menu k, i ∈ cap k l) :
    Nonempty (NumericalClasses e E F B W xi pop a menu cap wt) := by
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hG (k : MassIndex F xi) := exists_greedy_data hell (menu k) (cap k) (wt k)
    (massPopulation pop a e E F xi k) (hcover k)
  let G := fun k => Classical.choice (hG k)
  refine ⟨⟨G,?_,?_⟩⟩
  · intro i hi
    let k := massTag F xi e E (a i)
    have him : i ∈ massPopulation pop a e E F xi k := mem_filter.mpr ⟨hi,rfl⟩
    have hb := (G k).value_bounds hell (hwt k) i him
    have hsub : massPopulation pop a e E F xi k ⊆ pop := filter_subset _ _
    have hlogpop := Real.log_le_log
      (Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨i,hi⟩)) hcount
    have hloge : Real.log e = -Real.log (1/e) := by simp [one_div]
    rw [Real.log_rpow he, hloge] at hlogpop
    have hlogbin := Submission.Lib.BR3PacketScore.log_card_div_le ⟨i,him⟩ hsub hell
    have hdiv : Real.log (pop.card : ℝ)/Real.log (1/e) ≤ B :=
      (div_le_iff₀ hell).mpr (by nlinarith only [hlogpop])
    exact ⟨hb.1,by linarith [hb.2]⟩
  · intro i hi
    exact massTag_bounds he he1 hE hxi (hmass i hi).1 (hmass i hi).2

namespace NumericalClasses

variable {I K : Type*} [DecidableEq I] [DecidableEq K]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

noncomputable def tag (C : NumericalClasses e E F B W xi pop a menu cap wt) (i : I) :
    MassIndex F xi × MaximumIndex B W xi :=
  let k := massTag F xi e E (a i)
  (k,ceilTag (B+W) xi ((C.greedy k).value i))

noncomputable def wholeClass (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (q : MassIndex F xi × MaximumIndex B W xi) : Finset I := pop.filter (fun i => C.tag i=q)

theorem wholeClass_eq (C : NumericalClasses e E F B W xi pop a menu cap wt) (hxi : 0 < xi)
    (q : MassIndex F xi × MaximumIndex B W xi) :
    C.wholeClass q = (massPopulation pop a e E F xi q.1).filter
      (fun i => (q.2.val : ℝ)*xi-xi < (C.greedy q.1).value i ∧
        (C.greedy q.1).value i ≤ (q.2.val : ℝ)*xi) := by
  ext i
  simp only [wholeClass, massPopulation, mem_filter]
  constructor
  · rintro ⟨hi,htag⟩
    have hk : massTag F xi e E (a i)=q.1 := congrArg Prod.fst htag
    have hj : ceilTag (B+W) xi ((C.greedy q.1).value i)=q.2 := by
      have hh := congrArg Prod.snd htag
      change ceilTag (B+W) xi ((C.greedy (massTag F xi e E (a i))).value i)=q.2 at hh
      rwa [hk] at hh
    have hr := C.maximum_range i hi
    rw [hk] at hr
    exact ⟨⟨hi,hk⟩,(ceilTag_eq_iff hxi hr.1 hr.2 q.2).mp hj⟩
  · rintro ⟨⟨hi,hk⟩,hbin⟩
    have hr := C.maximum_range i hi
    rw [hk] at hr
    have hj := (ceilTag_eq_iff hxi hr.1 hr.2 q.2).mpr hbin
    refine ⟨hi,?_⟩
    apply Prod.ext hk
    change ceilTag (B+W) xi ((C.greedy (massTag F xi e E (a i))).value i)=q.2
    rwa [hk]

/-- The whole source synthesis is the literal sum over all numerical
classes. Empty classes require no separate convention. -/
theorem sum_wholeClass {M : Type*} [AddCommMonoid M]
    (C : NumericalClasses e E F B W xi pop a menu cap wt) (f : I → M) :
    (∑ q, ∑ i ∈ C.wholeClass q, f i)=∑ i ∈ pop, f i :=
  Finset.sum_fiberwise pop C.tag f

theorem wholeClass_mass (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (q : MassIndex F xi × MaximumIndex B W xi) (i : I) (hi : i ∈ C.wholeClass q) :
    binMass e E xi q.1 ≤ a i ∧ a i ≤ e^(-xi)*binMass e E xi q.1 := by
  have hip := (mem_filter.mp hi).1
  have hk : massTag F xi e E (a i)=q.1 := congrArg Prod.fst (mem_filter.mp hi).2
  simpa only [hk] using C.coefficient_bin i hip

theorem wholeClass_cap_upper (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (hxi : 0 < xi) (q : MassIndex F xi × MaximumIndex B W xi)
    (l : K) (hl : l ∈ menu q.1) (hne : (C.wholeClass q ∩ cap q.1 l).Nonempty) :
    Real.log ((C.wholeClass q ∩ cap q.1 l).card : ℝ)/Real.log (1/e)+wt q.1 l ≤
      (q.2.val : ℝ)*xi := by
  rw [C.wholeClass_eq hxi q] at hne ⊢
  exact (C.greedy q.1).cap_upper _ xi l hl hne

/-- Whole assigned fibers survive the maximum subdivision in full.
Their lower count still refers to the population before any later
alignment or velocity subdivision. -/
theorem wholeClass_assigned_fiber (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (hxi : 0 < xi) (q : MassIndex F xi × MaximumIndex B W xi)
    (i : I) (hi : i ∈ C.wholeClass q) :
    let fiber := (massPopulation pop a e E F xi q.1).filter
      (fun j => (C.greedy q.1).assign j=(C.greedy q.1).assign i)
    fiber ⊆ C.wholeClass q ∧
      (q.2.val : ℝ)*xi-xi-wt q.1 ((C.greedy q.1).assign i) <
        Real.log (fiber.card : ℝ)/Real.log (1/e) := by
  rw [C.wholeClass_eq hxi q] at hi ⊢
  exact (C.greedy q.1).fiber_lower _ xi i hi

end NumericalClasses

end Submission.Lib.BR3PacketClasses
