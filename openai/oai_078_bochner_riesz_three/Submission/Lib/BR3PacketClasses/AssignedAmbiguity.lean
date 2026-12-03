/-
Adapted from: here:o016
Retained assigned-cap laws with exact source/class ambiguity.
Written in this workspace using accepted finite score APIs.
-/

import Submission.Lib.BR3PacketClasses.MixtureAmbiguity
import Submission.Lib.BR3PacketClasses.AssignedMassComparison

namespace Submission.Lib.BR3PacketClasses.NumericalClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

/-- Positive classes have an actually normalized local assigned table. -/
theorem AssignedEarlierLaw.local_probability {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (j : J) (hj : pi j ≠ 0) :
    (∑ i, ∑ l, T.table j i l)=1 := by
  have hh := T.class_marginal j
  simp only [assignedMixture,← Finset.mul_sum] at hh
  exact (mul_left_cancel₀ hj (by simpa only [mul_one] using hh :
    pi j*(∑ i, ∑ l, T.table j i l)=pi j*1))

/-- The actual retained earlier law pays only for class ambiguity after
its physical source is known. -/
theorem AssignedEarlierLaw.score_with_ambiguity {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      packetScoreNat T.law a (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e))+
        sourceClassAmbiguity pi T.table+xi*Real.log (1/e)/2 := by
  have hscore : (∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      (∑ j, pi j*packetScoreNat (T.table j) a
        (fun l => wt (parent j).1 (T.caps j l)) (Real.log (1/e)))+xi*Real.log (1/e)/2 := by
    calc
      _ ≤ ∑ j, pi j*(packetScoreNat (T.table j) a
          (fun l => wt (parent j).1 (T.caps j l)) (Real.log (1/e))+xi*Real.log (1/e)/2) := by
        apply sum_le_sum
        intro j _
        by_cases hj : 0 < pi j
        · exact mul_le_mul_of_nonneg_left (T.local_score j hj) (hpi j)
        · have hz : pi j=0 := le_antisymm (not_lt.mp hj) (hpi j)
          rw [hz,zero_mul,zero_mul]
      _ = _ := by
        simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,T.class_probability,one_mul]
  have hm := assignedMixture_score_with_ambiguity pi T.table hpi T.nonneg T.local_probability a
    (fun j l => wt (parent j).1 (T.caps j l)) (Real.log (1/e))
  dsimp only [AssignedEarlierLaw.law]
  linarith only [hscore,hm]

/-- Physical masses preserve this sharp ambiguity charge on the same law. -/
theorem AssignedEarlierLaw.physical_score_with_ambiguity {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j)
    (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hmass : ∀ i l, 0 < T.law i l → a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      packetScoreNat T.law mass (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e))+
        sourceClassAmbiguity pi T.table+xi*Real.log (1/e)/2+3*Real.log Cnorm := by
  have hs := T.score_with_ambiguity hpi
  have hm := assigned_mass_score_le T.law (T.law_nonneg hpi) T.probability a mass
    (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e)) hCnorm
    (fun i l hil => ⟨(T.support i l hil).2.2.2.2,hmass i l hil⟩)
  linarith only [hs,hm]

/-- A source-determined geometric class has zero ambiguity, so its full
current class entropy is retained without a class-population error. -/
theorem AssignedEarlierLaw.physical_score_with_source_label {J : Type*} [Fintype J]
    [DecidableEq J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j)
    (label : I → J) (hlabel : ∀ j, ∀ i ∈ ret j, label i=j)
    (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hmass : ∀ i l, 0 < T.law i l → a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      packetScoreNat T.law mass (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e))+
        xi*Real.log (1/e)/2+3*Real.log Cnorm := by
  have hs := T.physical_score_with_ambiguity hpi mass hCnorm hmass
  have hz := sourceClassAmbiguity_eq_zero_of_source pi T.table hpi T.nonneg T.class_probability
    T.local_probability label (fun j i l hil => hlabel j i (T.support i ⟨j,l⟩ hil).2.1)
  simpa only [hz,add_zero] using hs

/-- The literal list of retained classes which actually contain a source. -/
noncomputable def retainedSourceClasses {J : Type*} [Fintype J]
    (ret : J → Finset I) (i : I) : Finset J :=
  univ.filter (fun j => i ∈ ret j)

/-- The finite class ambiguity is derived from literal retained-source
membership lists. No conditional-entropy premise is required. -/
theorem AssignedEarlierLaw.physical_score_with_source_lists {J : Type*} [Fintype J]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (hpi : ∀ j, 0 ≤ pi j)
    {M : ℝ} (hcard : ∀ i, ((retainedSourceClasses ret i).card : ℝ) ≤ M)
    (mass : I → ℝ) {Cnorm : ℝ} (hCnorm : 0 < Cnorm)
    (hmass : ∀ i l, 0 < T.law i l → a i ≤ Cnorm^2*mass i) :
    (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue (parent j) (ret j)) ≤
      packetScoreNat T.law mass (fun l => wt (parent l.1).1 (T.caps l.1 l.2)) (Real.log (1/e))+
        Real.log M+xi*Real.log (1/e)/2+3*Real.log Cnorm := by
  have hs := T.physical_score_with_ambiguity hpi mass hCnorm hmass
  have he := sourceClassAmbiguity_le_log_list_bound pi T.table hpi T.nonneg T.class_probability
    T.local_probability (retainedSourceClasses ret)
    (fun j i l hil => mem_filter.mpr ⟨mem_univ j,(T.support i ⟨j,l⟩ hil).2.1⟩) hcard
  linarith only [hs,he]

end Submission.Lib.BR3PacketClasses.NumericalClasses
