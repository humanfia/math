/-
Adapted from: here:o016

Assigned and exact isotropic continuations of the same source law.
-/

import Submission.Lib.BR3PacketClasses.RetainedClassScore
import Submission.Lib.BR3PacketClasses.AssignedMixture

namespace Submission.Lib.BR3PacketClasses.NumericalClasses

open Finset
open scoped BigOperators Classical

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

noncomputable def retainedAssignedValue (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (q : MassIndex F xi × MaximumIndex B W xi) (ret : Finset I) : ℝ :=
  Real.log ((C.wholeClass q).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi q.1)+
    ((q.2.val : ℝ)*xi)*Real.log (1/e)/2-
    (3/2 : ℝ)*Real.log (((C.wholeClass q).card : ℝ)/ret.card)

/-- One actual earlier table, with its source and selected-class marginals
and retained score all certified on the same construction. -/
structure AssignedEarlierLaw {J : Type*} [Fintype J]
    (C : NumericalClasses e E F B W xi pop a menu cap wt) (pi : J → ℝ)
    (parent : J → MassIndex F xi × MaximumIndex B W xi) (ret : J → Finset I) where
  n : J → ℕ
  caps : ∀ j, Fin (n j) → K
  table : ∀ j, I → Fin (n j) → ℝ
  retained_subset : ∀ j, ret j ⊆ C.wholeClass (parent j)
  caps_injective : ∀ j, Function.Injective (caps j)
  nonneg : ∀ j i l, 0 ≤ table j i l
  uniform_definition : ∀ j, 0 < pi j → ∀ i l,
    table j i l=assignedTable (ret j) (C.greedy (parent j).1).assign (caps j) i l
  probability : (∑ i, ∑ l, assignedMixture pi table i l)=1
  source_marginal : ∀ i, (∑ l, assignedMixture pi table i l)=
    ∑ j, if i ∈ ret j then pi j/(ret j).card else 0
  joint_source_marginal : ∀ j i, (∑ l : Fin (n j), assignedMixture pi table i ⟨j,l⟩)=
    if i ∈ ret j then pi j/(ret j).card else 0
  class_marginal : ∀ j, (∑ i, ∑ l : Fin (n j), assignedMixture pi table i ⟨j,l⟩)=pi j
  support : ∀ i l, 0 < assignedMixture pi table i l → 0 < pi l.1 ∧ i ∈ ret l.1 ∧
    caps l.1 l.2 ∈ menu (parent l.1).1 ∧ i ∈ cap (parent l.1).1 (caps l.1 l.2) ∧ 0 < a i
  local_score : ∀ j, 0 < pi j → C.retainedAssignedValue (parent j) (ret j) ≤
    Submission.Lib.BR3PacketScore.packetScoreNat (table j) a
      (fun l => wt (parent j).1 (caps j l)) (Real.log (1/e))+xi*Real.log (1/e)/2
  score : (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
    Submission.Lib.BR3PacketScore.packetScoreNat (assignedMixture pi table) a
      (fun l => wt (parent l.1).1 (caps l.1 l.2)) (Real.log (1/e))+
      Real.log (Fintype.card J)+xi*Real.log (1/e)/2

noncomputable def AssignedEarlierLaw.law {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) : I → ((j : J) × Fin (T.n j)) → ℝ :=
  assignedMixture pi T.table

theorem AssignedEarlierLaw.law_nonneg {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j) (i : I)
    (l : (j : J) × Fin (T.n j)) : 0 ≤ T.law i l :=
  mul_nonneg (hpi _) (T.nonneg _ _ _)

/-- The record's class marginal is the normalized current marginal. -/
theorem AssignedEarlierLaw.class_probability {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) : (∑ j, pi j)=1 := by
  calc
    _ = ∑ j, ∑ i, ∑ l : Fin (T.n j), T.law i ⟨j,l⟩ := by
      apply sum_congr rfl
      intro j _
      exact (T.class_marginal j).symm
    _ = ∑ i, ∑ j, ∑ l : Fin (T.n j), T.law i ⟨j,l⟩ := Finset.sum_comm
    _ = ∑ i, ∑ l, T.law i l := by simp only [Fintype.sum_sigma]
    _ = 1 := T.probability

/-- Every positive current class actually contains a retained source. -/
theorem AssignedEarlierLaw.retained_nonempty {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j) (j : J) (hj : 0 < pi j) :
    (ret j).Nonempty := by
  have hs := hj
  rw [← T.class_marginal j] at hs
  change 0 < ∑ i, ∑ l : Fin (T.n j), T.law i ⟨j,l⟩ at hs
  obtain ⟨i,-,hi⟩ := (sum_pos_iff_of_nonneg (fun i _ =>
    sum_nonneg (fun l _ => T.law_nonneg hpi i ⟨j,l⟩))).mp hs
  obtain ⟨l,-,hil⟩ := (sum_pos_iff_of_nonneg (fun l _ => T.law_nonneg hpi i ⟨j,l⟩)).mp hi
  exact ⟨i,(T.support i ⟨j,l⟩ hil).2.1⟩

/-- Construct the earlier assigned-cap table with its actual current
class mixture, exact uniform source marginal and retained score. Shared
physical rows are kept once, with only the numerical-class alphabet cost. -/
theorem exists_mixed_retained_assigned_score {J : Type*} [Fintype J]
    (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (he : 0 < e) (he1 : e < 1) (hE : 0 < E) (hxi : 0 < xi)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (parent : J → MassIndex F xi × MaximumIndex B W xi) (ret : J → Finset I)
    (hret : ∀ j, ret j ⊆ C.wholeClass (parent j))
    (hne : ∀ j, 0 < pi j → (ret j).Nonempty) :
    Nonempty (AssignedEarlierLaw C pi parent ret) := by
  classical
  have hex (j : J) : ∃ (n : ℕ) (caps : Fin n → K) (p : I → Fin n → ℝ),
      Function.Injective caps ∧ (∀ i l, 0 ≤ p i l) ∧
      (0 < pi j →
        (∀ i l, p i l=assignedTable (ret j) (C.greedy (parent j).1).assign caps i l) ∧
        (∑ i, ∑ l, p i l)=1 ∧
        (∀ i, (∑ l, p i l)=if i ∈ ret j then 1/((ret j).card : ℝ) else 0) ∧
        (∀ i l, 0 < p i l → caps l ∈ menu (parent j).1 ∧ i ∈ cap (parent j).1 (caps l)) ∧
        C.retainedAssignedValue (parent j) (ret j) ≤
          Submission.Lib.BR3PacketScore.packetScoreNat p a
            (fun l => wt (parent j).1 (caps l)) (Real.log (1/e))+xi*Real.log (1/e)/2) := by
    by_cases hj : 0 < pi j
    · obtain ⟨n,caps,p,hinj,hdef,hnn,hprob,hrow,hcap,hs⟩ :=
        C.exists_retained_assigned_score he he1 hE hxi (parent j) (ret j) (hret j) (hne j hj)
      exact ⟨n,caps,p,hinj,hnn,fun _ => ⟨hdef,hprob,hrow,hcap,hs⟩⟩
    · refine ⟨0,fun l => Fin.elim0 l,fun _ l => Fin.elim0 l,?_,?_,fun h => (hj h).elim⟩
      · intro l
        exact Fin.elim0 l
      · intro i l
        exact Fin.elim0 l
  choose n caps p hinj hp hpos using hex
  let q := assignedMixture pi p
  have hlocal (j : J) (hj : pi j ≠ 0) : (∑ i, ∑ l, p j i l)=1 :=
    (hpos j (lt_of_le_of_ne (hpi j) (Ne.symm hj))).2.1
  have hrow (j : J) (hj : 0 < pi j) := (hpos j hj).2.2.1
  have hscore : (∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      (∑ j, pi j*Submission.Lib.BR3PacketScore.packetScoreNat (p j) a
        (fun l => wt (parent j).1 (caps j l)) (Real.log (1/e)))+xi*Real.log (1/e)/2 := by
    calc
      _ ≤ ∑ j, pi j*(Submission.Lib.BR3PacketScore.packetScoreNat (p j) a
          (fun l => wt (parent j).1 (caps j l)) (Real.log (1/e))+xi*Real.log (1/e)/2) := by
        apply sum_le_sum
        intro j _
        by_cases hj : 0 < pi j
        · exact mul_le_mul_of_nonneg_left (hpos j hj).2.2.2.2 (hpi j)
        · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
          rw [hz,zero_mul,zero_mul]
      _ = _ := by simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hprob,one_mul]
  have hmixed := assignedMixture_score_with_class_entropy pi p hpi hprob hp a
    (fun j l => wt (parent j).1 (caps j l)) (Real.log (1/e))
  refine ⟨{
    n := n
    caps := caps
    table := p
    retained_subset := hret
    caps_injective := hinj
    nonneg := hp
    uniform_definition := fun j hj => (hpos j hj).1
    probability := assignedMixture_probability pi p hprob hlocal
    source_marginal := assignedMixture_uniform_row pi p ret hpi hrow
    joint_source_marginal := assignedMixture_uniform_class_row pi p ret hpi hrow
    class_marginal := assignedMixture_class_mass pi p hlocal
    support := ?_
    local_score := fun j hj => (hpos j hj).2.2.2.2
    score := by linarith only [hscore,hmixed]
  }⟩
  intro i l hil
  have hnepi : pi l.1 ≠ 0 := (mul_ne_zero_iff.mp hil.ne').1
  have hpi' : 0 < pi l.1 := lt_of_le_of_ne (hpi l.1) (Ne.symm hnepi)
  have hpl : 0 < p l.1 i l.2 := (mul_pos_iff_of_pos_left hpi').mp hil
  have hcaps := (hpos l.1 hpi').2.2.2.1 i l.2 hpl
  have hir : i ∈ ret l.1 := by
    rw [(hpos l.1 hpi').1] at hpl
    dsimp only [assignedTable] at hpl
    split_ifs at hpl with hmem
    · exact hmem.1
    · exact (lt_irrefl _ hpl).elim
  exact ⟨hpi',hir,hcaps.1,hcaps.2,(binMass_pos he hE (parent l.1).1).trans_le
    (C.wholeClass_mass (parent l.1) i (hret l.1 hir)).1⟩

end Submission.Lib.BR3PacketClasses.NumericalClasses
