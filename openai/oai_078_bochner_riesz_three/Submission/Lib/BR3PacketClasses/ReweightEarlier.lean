/-
Adapted from: here:o016
Reweight fixed retained-source and assigned-cap tables by the actual current class law.
Written in this workspace using accepted score and finite-table APIs.
-/

import Submission.Lib.BR3PacketClasses.AssignedAmbiguity

namespace Submission.Lib.BR3PacketClasses.NumericalClasses

open Finset
open scoped BigOperators Classical

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

/-- The exact joint marginal determines the local uniform source row on
every positive current class. -/
theorem AssignedEarlierLaw.local_uniform_row {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (j : J) (hj : pi j ≠ 0) (i : I) :
    (∑ l, T.table j i l)=if i ∈ ret j then 1/((ret j).card : ℝ) else 0 := by
  have hh := T.joint_source_marginal j i
  simp only [assignedMixture,← Finset.mul_sum] at hh
  by_cases hi : i ∈ ret j
  · rw [ite_eq_left hi] at hh ⊢
    apply mul_left_cancel₀ hj
    calc
      _ = pi j/(ret j).card := hh
      _ = _ := by ring
  · rw [ite_eq_right hi] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_left hj

/-- Reweight the fixed prepared tables after a current numerical event is
selected. Source sets, assigned caps, local tables and physical observations
stay fixed. Only the ACTUAL current class probabilities change. -/
noncomputable def AssignedEarlierLaw.reweight {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (pi' : J → ℝ) (hpi' : ∀ j, 0 ≤ pi' j)
    (hprob' : ∑ j, pi' j=1) (hdom : ∀ j, 0 < pi' j → 0 < pi j) :
    AssignedEarlierLaw C pi' parent ret := by
  classical
  have hlocal (j : J) (hj : pi' j ≠ 0) : (∑ i, ∑ l, T.table j i l)=1 :=
    T.local_probability j (hdom j (lt_of_le_of_ne (hpi' j) (Ne.symm hj))).ne'
  have hrow (j : J) (hj : 0 < pi' j) := T.local_uniform_row j (hdom j hj).ne'
  have hscore : (∑ j, pi' j*C.retainedAssignedValue (parent j) (ret j)) ≤
      (∑ j, pi' j*Submission.Lib.BR3PacketScore.packetScoreNat (T.table j) a
        (fun l => wt (parent j).1 (T.caps j l)) (Real.log (1/e)))+xi*Real.log (1/e)/2 := by
    calc
      _ ≤ ∑ j, pi' j*(Submission.Lib.BR3PacketScore.packetScoreNat (T.table j) a
          (fun l => wt (parent j).1 (T.caps j l)) (Real.log (1/e))+xi*Real.log (1/e)/2) := by
        apply sum_le_sum
        intro j _
        by_cases hj : 0 < pi' j
        · exact mul_le_mul_of_nonneg_left (T.local_score j (hdom j hj)) (hpi' j)
        · have hz : pi' j=0 := le_antisymm (not_lt.mp hj) (hpi' j)
          rw [hz,zero_mul,zero_mul]
      _ = _ := by simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hprob',one_mul]
  have hmixed := assignedMixture_score_with_class_entropy pi' T.table hpi' hprob' T.nonneg a
    (fun j l => wt (parent j).1 (T.caps j l)) (Real.log (1/e))
  exact {
    n := T.n
    caps := T.caps
    table := T.table
    retained_subset := T.retained_subset
    caps_injective := T.caps_injective
    nonneg := T.nonneg
    uniform_definition := fun j hj => T.uniform_definition j (hdom j hj)
    probability := assignedMixture_probability pi' T.table hprob' hlocal
    source_marginal := assignedMixture_uniform_row pi' T.table ret hpi' hrow
    joint_source_marginal := assignedMixture_uniform_class_row pi' T.table ret hpi' hrow
    class_marginal := assignedMixture_class_mass pi' T.table hlocal
    support := by
      intro i l hil
      have hn : pi' l.1 ≠ 0 := (mul_ne_zero_iff.mp hil.ne').1
      have hj : 0 < pi' l.1 := lt_of_le_of_ne (hpi' l.1) (Ne.symm hn)
      have hp : 0 < T.table l.1 i l.2 := (mul_pos_iff_of_pos_left hj).mp hil
      have hs := T.support i l (mul_pos (hdom l.1 hj) hp)
      exact ⟨hj,hs.2⟩
    local_score := fun j hj => T.local_score j (hdom j hj)
    score := by linarith only [hscore,hmixed]
  }

/-- The actual reweighted law uses exactly the original fixed local tables. -/
theorem AssignedEarlierLaw.reweight_law {J : Type*} [Fintype J]
    {C : NumericalClasses e E F B W xi pop a menu cap wt} {pi : J → ℝ}
    {parent : J → MassIndex F xi × MaximumIndex B W xi} {ret : J → Finset I}
    (T : AssignedEarlierLaw C pi parent ret) (pi' : J → ℝ) (hpi' : ∀ j, 0 ≤ pi' j)
    (hprob' : ∑ j, pi' j=1) (hdom : ∀ j, 0 < pi' j → 0 < pi j)
    (i : I) (l : (j : J) × Fin (T.n j)) :
    (T.reweight pi' hpi' hprob' hdom).law i l=pi' l.1*T.table l.1 i l.2 := rfl

end Submission.Lib.BR3PacketClasses.NumericalClasses
