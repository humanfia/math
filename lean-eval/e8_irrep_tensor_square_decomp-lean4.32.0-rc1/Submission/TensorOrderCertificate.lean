import Submission.TensorDominant

namespace Submission.TensorOrderCertificate

open Submission.TensorDominant Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

abbrev BoundaryStatement (h : Fin 40) : Prop :=
  ∀ d : Fin 40, d ≠ h → casimir h ≤ casimir d →
    ∃ k : Fin 8,
      inverseCoordinate (label h) k <
        inverseCoordinate (label d) k

theorem boundary_00 : BoundaryStatement 0 := of_decide_eq_true rfl
theorem boundary_01 : BoundaryStatement 1 := of_decide_eq_true rfl
theorem boundary_02 : BoundaryStatement 2 := of_decide_eq_true rfl
theorem boundary_03 : BoundaryStatement 3 := of_decide_eq_true rfl
theorem boundary_04 : BoundaryStatement 4 := of_decide_eq_true rfl
theorem boundary_05 : BoundaryStatement 5 := of_decide_eq_true rfl
theorem boundary_06 : BoundaryStatement 6 := of_decide_eq_true rfl
theorem boundary_07 : BoundaryStatement 7 := of_decide_eq_true rfl
theorem boundary_08 : BoundaryStatement 8 := of_decide_eq_true rfl
theorem boundary_09 : BoundaryStatement 9 := of_decide_eq_true rfl
theorem boundary_10 : BoundaryStatement 10 := of_decide_eq_true rfl
theorem boundary_11 : BoundaryStatement 11 := of_decide_eq_true rfl
theorem boundary_12 : BoundaryStatement 12 := of_decide_eq_true rfl
theorem boundary_13 : BoundaryStatement 13 := of_decide_eq_true rfl
theorem boundary_14 : BoundaryStatement 14 := of_decide_eq_true rfl
theorem boundary_15 : BoundaryStatement 15 := of_decide_eq_true rfl
theorem boundary_16 : BoundaryStatement 16 := of_decide_eq_true rfl
theorem boundary_17 : BoundaryStatement 17 := of_decide_eq_true rfl
theorem boundary_18 : BoundaryStatement 18 := of_decide_eq_true rfl
theorem boundary_19 : BoundaryStatement 19 := of_decide_eq_true rfl
theorem boundary_20 : BoundaryStatement 20 := of_decide_eq_true rfl
theorem boundary_21 : BoundaryStatement 21 := of_decide_eq_true rfl
theorem boundary_22 : BoundaryStatement 22 := of_decide_eq_true rfl
theorem boundary_23 : BoundaryStatement 23 := of_decide_eq_true rfl
theorem boundary_24 : BoundaryStatement 24 := of_decide_eq_true rfl
theorem boundary_25 : BoundaryStatement 25 := of_decide_eq_true rfl
theorem boundary_26 : BoundaryStatement 26 := of_decide_eq_true rfl
theorem boundary_27 : BoundaryStatement 27 := of_decide_eq_true rfl
theorem boundary_28 : BoundaryStatement 28 := of_decide_eq_true rfl
theorem boundary_29 : BoundaryStatement 29 := of_decide_eq_true rfl
theorem boundary_30 : BoundaryStatement 30 := of_decide_eq_true rfl
theorem boundary_31 : BoundaryStatement 31 := of_decide_eq_true rfl
theorem boundary_32 : BoundaryStatement 32 := of_decide_eq_true rfl
theorem boundary_33 : BoundaryStatement 33 := of_decide_eq_true rfl
theorem boundary_34 : BoundaryStatement 34 := of_decide_eq_true rfl
theorem boundary_35 : BoundaryStatement 35 := of_decide_eq_true rfl
theorem boundary_36 : BoundaryStatement 36 := of_decide_eq_true rfl
theorem boundary_37 : BoundaryStatement 37 := of_decide_eq_true rfl
theorem boundary_38 : BoundaryStatement 38 := of_decide_eq_true rfl
theorem boundary_39 : BoundaryStatement 39 := of_decide_eq_true rfl

theorem exists_inverseCoordinate_gt_of_ne_of_casimir_le
    (h d : Fin 40) (hne : d ≠ h)
    (hcas : casimir h ≤ casimir d) :
    ∃ k : Fin 8,
      inverseCoordinate (label h) k <
        inverseCoordinate (label d) k := by
  fin_cases h
  · exact boundary_00 d hne hcas
  · exact boundary_01 d hne hcas
  · exact boundary_02 d hne hcas
  · exact boundary_03 d hne hcas
  · exact boundary_04 d hne hcas
  · exact boundary_05 d hne hcas
  · exact boundary_06 d hne hcas
  · exact boundary_07 d hne hcas
  · exact boundary_08 d hne hcas
  · exact boundary_09 d hne hcas
  · exact boundary_10 d hne hcas
  · exact boundary_11 d hne hcas
  · exact boundary_12 d hne hcas
  · exact boundary_13 d hne hcas
  · exact boundary_14 d hne hcas
  · exact boundary_15 d hne hcas
  · exact boundary_16 d hne hcas
  · exact boundary_17 d hne hcas
  · exact boundary_18 d hne hcas
  · exact boundary_19 d hne hcas
  · exact boundary_20 d hne hcas
  · exact boundary_21 d hne hcas
  · exact boundary_22 d hne hcas
  · exact boundary_23 d hne hcas
  · exact boundary_24 d hne hcas
  · exact boundary_25 d hne hcas
  · exact boundary_26 d hne hcas
  · exact boundary_27 d hne hcas
  · exact boundary_28 d hne hcas
  · exact boundary_29 d hne hcas
  · exact boundary_30 d hne hcas
  · exact boundary_31 d hne hcas
  · exact boundary_32 d hne hcas
  · exact boundary_33 d hne hcas
  · exact boundary_34 d hne hcas
  · exact boundary_35 d hne hcas
  · exact boundary_36 d hne hcas
  · exact boundary_37 d hne hcas
  · exact boundary_38 d hne hcas
  · exact boundary_39 d hne hcas

end Submission.TensorOrderCertificate
