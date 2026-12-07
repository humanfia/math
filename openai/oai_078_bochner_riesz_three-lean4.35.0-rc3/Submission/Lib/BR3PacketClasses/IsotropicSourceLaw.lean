/-
Adapted from: here:o016

Assigned and exact isotropic continuations of the same source law.
-/

import Submission.Lib.BR3PacketClasses.AssignedAmbiguity
import Submission.Lib.BR3PacketClasses.AssignedMassComparison
import Submission.Lib.BR3PacketClasses.PhysicalCredit

namespace Submission.Lib.BR3PacketClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

/-- Keep the source-uniform current class mixture, labeling each source
by its own exact isotropic boundary aperture. -/
noncomputable def isotropicSourceLaw {J I : Type*} [DecidableEq I]
    (pi : J → ℝ) (ret : J → Finset I) : I → ((_j : J) × I) → ℝ :=
  assignedMixture pi (fun j => assignedTable (ret j) id id)

theorem diagonal_uniform_row {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (i : I) :
    (∑ l : I, assignedTable S id id i l)=if i ∈ S then 1/(S.card : ℝ) else 0 := by
  simpa only [mul_one] using assignedTable_row (cls:=S) (E:=id) (κ:=id)
    Function.injective_id (fun i _ => ⟨i,rfl⟩) i (fun _ => (1 : ℝ))

/-- An exact isotropic source label has zero conditional row entropy. -/
theorem diagonal_uniform_score_ge {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (hne : S.Nonempty) (mass : I → ℝ) {m0 : ℝ} (hm0 : 0 < m0)
    (hmass : ∀ i ∈ S, m0 ≤ mass i) (weight ell : ℝ) :
    Real.log (S.card : ℝ)+(3/2 : ℝ)*Real.log m0+(ell/2)*weight ≤
      packetScoreNat (assignedTable S id id) mass (fun _ => weight) ell := by
  have hcap (l : I) (hl : (S.filter (fun i => id i=id l)).Nonempty) :
      weight*ell-0*ell ≤ Real.log ((S.filter (fun i => id i=id l)).card : ℝ)+ell*weight := by
    obtain ⟨i,hi⟩ := hl
    obtain ⟨hiS,hil⟩ := mem_filter.mp hi
    change i=l at hil
    have hlS : l ∈ S := hil ▸ hiS
    have hf : S.filter (fun i => id i=id l)={l} := by
      ext i
      simp only [mem_filter,mem_singleton]
      constructor
      · exact And.right
      · intro hi
        subst i
        exact ⟨hlS,rfl⟩
    rw [hf,card_singleton,Nat.cast_one,Real.log_one]
    nlinarith
  have hs := assignedTable_retained_score (ell:=ell) (g:=weight) (xi:=0)
    S S id id Function.injective_id (fun i _ => ⟨i,rfl⟩) (fun _ h => h) hne mass
    (fun _ => weight) hm0 hmass hcap
  have hN : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  simp only [div_self hN.ne',Real.log_one,mul_zero,zero_mul,zero_div,sub_zero,add_zero] at hs
  linarith only [hs]

theorem isotropicSourceLaw_nonneg {J I : Type*} [DecidableEq I]
    (pi : J → ℝ) (ret : J → Finset I) (hpi : ∀ j, 0 ≤ pi j) (i : I) (l : (_j : J) × I) :
    0 ≤ isotropicSourceLaw pi ret i l :=
  mul_nonneg (hpi _) (assignedTable_nonneg (ret l.1) id id i l.2)

theorem isotropicSourceLaw_joint_row {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    (pi : J → ℝ) (ret : J → Finset I) (hpi : ∀ j, 0 ≤ pi j) (j : J) (i : I) :
    (∑ l : I, isotropicSourceLaw pi ret i ⟨j,l⟩)=
      if i ∈ ret j then pi j/(ret j).card else 0 :=
  assignedMixture_uniform_class_row pi _ ret hpi (fun j _ => diagonal_uniform_row (ret j)) j i

theorem isotropicSourceLaw_row {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    (pi : J → ℝ) (ret : J → Finset I) (hpi : ∀ j, 0 ≤ pi j) (i : I) :
    (∑ l, isotropicSourceLaw pi ret i l)=
      ∑ j, if i ∈ ret j then pi j/(ret j).card else 0 :=
  assignedMixture_uniform_row pi _ ret hpi (fun j _ => diagonal_uniform_row (ret j)) i

theorem isotropicSourceLaw_probability {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    (pi : J → ℝ) (ret : J → Finset I) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (hne : ∀ j, 0 < pi j → (ret j).Nonempty) :
    (∑ i, ∑ l, isotropicSourceLaw pi ret i l)=1 := by
  apply assignedMixture_probability pi _ hprob
  intro j hj
  exact assignedTable_probability (cls:=ret j) (E:=id) (κ:=id) Function.injective_id
    (fun i _ => ⟨i,rfl⟩) (hne j (lt_of_le_of_ne (hpi j) (Ne.symm hj)))

theorem isotropicSourceLaw_support {J I : Type*} [DecidableEq I]
    (pi : J → ℝ) (ret : J → Finset I) (i : I) (l : (_j : J) × I)
    (hi : 0 < isotropicSourceLaw pi ret i l) : 0 < pi l.1 ∧ i ∈ ret l.1 ∧ i=l.2 := by
  dsimp only [isotropicSourceLaw,assignedMixture,assignedTable] at hi
  split_ifs at hi with hm
  · have hN : 0 < ((ret l.1).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hm.1⟩)
    exact ⟨(mul_pos_iff_of_pos_right (one_div_pos.mpr hN)).mp hi,hm⟩
  · simp only [mul_zero] at hi
    exact (lt_irrefl _ hi).elim

namespace NumericalClasses

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

/-- The separate exact isotropic continuation score uses the retained
population and coefficient floor, with no assigned-fiber entropy gain. -/
theorem isotropic_source_score {J : Type*} [Fintype J]
    (C : NumericalClasses e E F B W xi pop a menu cap wt) (he : 0 < e) (hE : 0 < E)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (parent : J → MassIndex F xi × MaximumIndex B W xi) (ret : J → Finset I)
    (hret : ∀ j, ret j ⊆ C.wholeClass (parent j))
    (hne : ∀ j, 0 < pi j → (ret j).Nonempty) (weight : ℝ) :
    (∑ j, Real.negMulLog (pi j))+
      (∑ j, pi j*(Real.log ((ret j).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+
        (Real.log (1/e)/2)*weight)) ≤
      packetScoreNat (isotropicSourceLaw pi ret) a (fun _ => weight) (Real.log (1/e))+
        Real.log (Fintype.card J) := by
  have hlocal (j : J) (hj : 0 < pi j) := diagonal_uniform_score_ge (ret j) (hne j hj) a
    (binMass_pos he hE (parent j).1) (fun i hi => (C.wholeClass_mass (parent j) i (hret j hi)).1)
    weight (Real.log (1/e))
  have hs := sum_le_sum (s:=univ) (fun j _ => show pi j*(Real.log ((ret j).card : ℝ)+
      (3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+(Real.log (1/e)/2)*weight) ≤
      pi j*packetScoreNat (assignedTable (ret j) id id) a (fun _ => weight) (Real.log (1/e)) from by
    by_cases hj : 0 < pi j
    · exact mul_le_mul_of_nonneg_left (hlocal j hj) (hpi j)
    · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
      rw [hz,zero_mul,zero_mul])
  have hm := assignedMixture_score_with_class_entropy pi (fun j => assignedTable (ret j) id id)
    hpi hprob (fun j => assignedTable_nonneg (ret j) id id) a (fun _ _ => weight) (Real.log (1/e))
  calc
    _ ≤ (∑ j, Real.negMulLog (pi j))+
        (∑ j, pi j*packetScoreNat (assignedTable (ret j) id id) a (fun _ => weight) (Real.log (1/e))) := by
      linarith only [hs]
    _ ≤ _ := hm

/-- The assigned and exact isotropic continuations have the SAME joint
class/source law, hence the same geometric credit and all class-dependent
source statistics. Their aperture assignments are allowed to differ. -/
theorem AssignedEarlierLaw.isotropic_source_statistic {J Y : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j) (X : J → I → Y) (y : Y) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass
        (fun z : I × ((_j : J) × I) => isotropicSourceLaw pi ret z.1 z.2)
        (fun z => X z.2.1 z.1) y=
      Submission.Lib.BR3PacketFinite.Information.fiberMass
        (fun z : I × ((j : J) × Fin (T.n j)) => T.law z.1 z.2)
        (fun z => X z.2.1 z.1) y := by
  let mu := fun j i => if i ∈ ret j then pi j/((ret j).card : ℝ) else 0
  rw [fiberMass_of_class_rows mu (isotropicSourceLaw pi ret)
      (isotropicSourceLaw_joint_row pi ret hpi) X y,
    fiberMass_of_class_rows mu T.law (fun j i => T.joint_source_marginal j i) X y]

/-- The separate isotropic score also holds for the canonical physical
masses, on the literal same-marginal isotropic law. -/
theorem isotropic_source_physical_score {J : Type*} [Fintype J]
    (C : NumericalClasses e E F B W xi pop a menu cap wt) (he : 0 < e) (hE : 0 < E)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (parent : J → MassIndex F xi × MaximumIndex B W xi) (ret : J → Finset I)
    (hret : ∀ j, ret j ⊆ C.wholeClass (parent j))
    (hne : ∀ j, 0 < pi j → (ret j).Nonempty) (weight : ℝ)
    (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hcanonical : ∀ i, a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+
      (∑ j, pi j*(Real.log ((ret j).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+
        (Real.log (1/e)/2)*weight)) ≤
      packetScoreNat (isotropicSourceLaw pi ret) mass (fun _ => weight) (Real.log (1/e))+
        Real.log (Fintype.card J)+3*Real.log Cnorm := by
  have hs := C.isotropic_source_score he hE pi hpi hprob parent ret hret hne weight
  have hm := assigned_mass_score_le (isotropicSourceLaw pi ret)
    (isotropicSourceLaw_nonneg pi ret hpi) (isotropicSourceLaw_probability pi ret hpi hprob hne)
    a mass (fun _ => weight) (Real.log (1/e)) hCnorm (fun i l hil => by
      have hmem := isotropicSourceLaw_support pi ret i l hil
      exact ⟨(binMass_pos he hE (parent l.1).1).trans_le
        (C.wholeClass_mass (parent l.1) i (hret l.1 hmem.2.1)).1,hcanonical i⟩)
  linarith only [hs,hm]

/-- The separate isotropic test retains geometric class entropy with
exactly its actual source/class ambiguity. -/
theorem isotropic_source_score_with_ambiguity {J : Type*} [Fintype J]
    (C : NumericalClasses e E F B W xi pop a menu cap wt) (he : 0 < e) (hE : 0 < E)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (_hprob : ∑ j, pi j=1)
    (parent : J → MassIndex F xi × MaximumIndex B W xi) (ret : J → Finset I)
    (hret : ∀ j, ret j ⊆ C.wholeClass (parent j))
    (hne : ∀ j, 0 < pi j → (ret j).Nonempty) (weight : ℝ) :
    (∑ j, Real.negMulLog (pi j))+
      (∑ j, pi j*(Real.log ((ret j).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+
        (Real.log (1/e)/2)*weight)) ≤
      packetScoreNat (isotropicSourceLaw pi ret) a (fun _ => weight) (Real.log (1/e))+
        sourceClassAmbiguity pi (fun j => assignedTable (ret j) id id) := by
  have hlocal (j : J) (hj : 0 < pi j) := diagonal_uniform_score_ge (ret j) (hne j hj) a
    (binMass_pos he hE (parent j).1) (fun i hi => (C.wholeClass_mass (parent j) i (hret j hi)).1)
    weight (Real.log (1/e))
  have hs := sum_le_sum (s:=univ) (fun j _ => show pi j*(Real.log ((ret j).card : ℝ)+
      (3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+(Real.log (1/e)/2)*weight) ≤
      pi j*packetScoreNat (assignedTable (ret j) id id) a (fun _ => weight) (Real.log (1/e)) from by
    by_cases hj : 0 < pi j
    · exact mul_le_mul_of_nonneg_left (hlocal j hj) (hpi j)
    · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
      rw [hz,zero_mul,zero_mul])
  have hlocalprob (j : J) (hj : pi j ≠ 0) :
      (∑ i, ∑ l, assignedTable (ret j) id id i l)=1 :=
    assignedTable_probability Function.injective_id (fun i _ => ⟨i,rfl⟩)
      (hne j (lt_of_le_of_ne (hpi j) (Ne.symm hj)))
  have hm := assignedMixture_score_with_ambiguity pi (fun j => assignedTable (ret j) id id)
    hpi (fun j => assignedTable_nonneg (ret j) id id) hlocalprob a
    (fun _ _ => weight) (Real.log (1/e))
  calc
    _ ≤ (∑ j, Real.negMulLog (pi j))+
        (∑ j, pi j*packetScoreNat (assignedTable (ret j) id id) a (fun _ => weight) (Real.log (1/e))) := by
      linarith only [hs]
    _ ≤ _ := hm.le

/-- The sharp isotropic score is preserved by canonical mass comparison. -/
theorem isotropic_source_physical_score_with_ambiguity {J : Type*} [Fintype J]
    (C : NumericalClasses e E F B W xi pop a menu cap wt) (he : 0 < e) (hE : 0 < E)
    (pi : J → ℝ) (hpi : ∀ j, 0 ≤ pi j) (hprob : ∑ j, pi j=1)
    (parent : J → MassIndex F xi × MaximumIndex B W xi) (ret : J → Finset I)
    (hret : ∀ j, ret j ⊆ C.wholeClass (parent j))
    (hne : ∀ j, 0 < pi j → (ret j).Nonempty) (weight : ℝ)
    (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hcanonical : ∀ i, a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+
      (∑ j, pi j*(Real.log ((ret j).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+
        (Real.log (1/e)/2)*weight)) ≤
      packetScoreNat (isotropicSourceLaw pi ret) mass (fun _ => weight) (Real.log (1/e))+
        sourceClassAmbiguity pi (fun j => assignedTable (ret j) id id)+3*Real.log Cnorm := by
  have hs := C.isotropic_source_score_with_ambiguity he hE pi hpi hprob parent ret hret hne weight
  have hm := assigned_mass_score_le (isotropicSourceLaw pi ret)
    (isotropicSourceLaw_nonneg pi ret hpi) (isotropicSourceLaw_probability pi ret hpi hprob hne)
    a mass (fun _ => weight) (Real.log (1/e)) hCnorm (fun i l hil => by
      have hmem := isotropicSourceLaw_support pi ret i l hil
      exact ⟨(binMass_pos he hE (parent l.1).1).trans_le
        (C.wholeClass_mass (parent l.1) i (hret l.1 hmem.2.1)).1,hcanonical i⟩)
  linarith only [hs,hm]

/-- The assigned and exact isotropic tests pay the SAME class ambiguity,
since they have the same joint class/source law. -/
theorem AssignedEarlierLaw.isotropic_ambiguity_eq {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j) :
    sourceClassAmbiguity pi (fun j => assignedTable (ret j) id id)=
      sourceClassAmbiguity pi T.table := by
  have hr (j : J) (i : I) : pi j*(∑ l : I, assignedTable (ret j) id id i l)=
      pi j*(∑ l, T.table j i l) := by
    have h := (isotropicSourceLaw_joint_row pi ret hpi j i).trans (T.joint_source_marginal j i).symm
    simpa only [isotropicSourceLaw,assignedMixture,← Finset.mul_sum] using h
  simp only [sourceClassAmbiguity]
  simp_rw [hr]

/-- Both actual earlier aperture assignments carry their separate
physical score with the SAME exact class/source ambiguity charge. -/
theorem AssignedEarlierLaw.isotropic_physical_score_with_ambiguity {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j) (he : 0 < e) (hE : 0 < E)
    (weight : ℝ) (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hcanonical : ∀ i, a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+
      (∑ j, pi j*(Real.log ((ret j).card : ℝ)+(3/2 : ℝ)*Real.log (binMass e E xi (parent j).1)+
        (Real.log (1/e)/2)*weight)) ≤
      packetScoreNat (isotropicSourceLaw pi ret) mass (fun _ => weight) (Real.log (1/e))+
        sourceClassAmbiguity pi T.table+3*Real.log Cnorm := by
  have hs := C.isotropic_source_physical_score_with_ambiguity he hE pi hpi T.class_probability
    parent ret T.retained_subset (T.retained_nonempty hpi) weight mass hCnorm hcanonical
  rwa [T.isotropic_ambiguity_eq hpi] at hs

end NumericalClasses
end Submission.Lib.BR3PacketClasses
