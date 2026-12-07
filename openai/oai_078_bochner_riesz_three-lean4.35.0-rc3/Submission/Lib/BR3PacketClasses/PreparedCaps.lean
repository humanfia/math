/-
Adapted from: here:o016

Finite coefficient/class preparation developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/PreparedCaps.lean.
Accepted greedy, fiber subdivision, winner, and precision lemmas are imported.
-/

import Submission.Lib.BR3PacketClasses.Classes
import Submission.Lib.BR3PacketClasses.Prepared

namespace Submission.Lib.BR3PacketClasses.NumericalClasses

open Finset
open scoped BigOperators Classical

variable {I K Mark P Wf : Type*} [DecidableEq I] [DecidableEq K] [DecidableEq Mark]
  [DecidableEq P] [DecidableEq Wf]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

abbrev ParentIndex (F B W xi : ℝ) := MassIndex F xi × MaximumIndex B W xi

noncomputable def preparedFamily (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (j : Prepared.Index pop (ParentIndex F B W xi) Mark) : Finset I :=
  Prepared.family pop C.tag mark coarse fine j

theorem preparedFamily_subset (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (j : Prepared.Index pop (ParentIndex F B W xi) Mark) :
    C.preparedFamily mark coarse fine j ⊆ C.wholeClass j.1 :=
  Prepared.family_subset_parent pop C.tag mark coarse fine j

theorem preparedFamily_mass (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (j : Prepared.Index pop (ParentIndex F B W xi) Mark)
    (i : I) (hi : i ∈ C.preparedFamily mark coarse fine j) :
    binMass e E xi j.1.1 ≤ a i ∧ a i ≤ e^(-xi)*binMass e E xi j.1.1 :=
  C.wholeClass_mass j.1 i (C.preparedFamily_subset mark coarse fine j hi)

/-- Every cap upper count passes to a prepared subset. The whole assigned
fiber lower bound is kept separately on the original whole class. -/
theorem preparedFamily_cap_upper (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (he : 0 < e) (he1 : e < 1) (hxi : 0 < xi)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (j : Prepared.Index pop (ParentIndex F B W xi) Mark)
    (l : K) (hl : l ∈ menu j.1.1)
    (hne : (C.preparedFamily mark coarse fine j ∩ cap j.1.1 l).Nonempty) :
    Real.log ((C.preparedFamily mark coarse fine j ∩ cap j.1.1 l).card : ℝ)/Real.log (1/e)+
      wt j.1.1 l ≤ (j.1.2.val : ℝ)*xi := by
  have hsub : C.preparedFamily mark coarse fine j ∩ cap j.1.1 l ⊆
      C.wholeClass j.1 ∩ cap j.1.1 l := by
    intro i hi
    exact mem_inter.mpr ⟨C.preparedFamily_subset mark coarse fine j (mem_inter.mp hi).1,
      (mem_inter.mp hi).2⟩
  have hell : 0 < Real.log (1/e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hlog := Submission.Lib.BR3PacketScore.log_card_div_le hne hsub hell
  have hwhole := C.wholeClass_cap_upper hxi j.1 l hl (hne.mono hsub)
  linarith

/-- The two physical population counts refer to distinct actual sets. -/
theorem preparedFamily_counts (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (j : Prepared.Index pop (ParentIndex F B W xi) Mark) :
    (C.preparedFamily mark coarse fine j).card ≤ (C.wholeClass j.1).card ∧
      (C.wholeClass j.1).card ≤ pop.card :=
  ⟨card_le_card (C.preparedFamily_subset mark coarse fine j),card_filter_le _ _⟩

end Submission.Lib.BR3PacketClasses.NumericalClasses
