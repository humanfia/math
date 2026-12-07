import Submission.TensorHighestWeights

namespace Submission.TensorShiftCertificate

open Submission.E8WeightLabels Submission.E8WeylReduce
open Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance zLabelDecidableEq : DecidableEq ZLabel :=
  Fintype.decidablePiFintype

def IndexedStatement (r : ZLabel) : Prop :=
  match labelIndex (PackedLabel.ofLabel r) with
  | none => ∀ j : Fin 40, r ≠ (label j).get
  | some j => j < 40 ∧ r = (label j).get

instance indexedStatementDecidable (r : ZLabel) :
    Decidable (IndexedStatement r) := by
  unfold IndexedStatement
  split <;> infer_instance

abbrev ShiftedStatement (d : Fin 40) : Prop :=
  ∀ (a : {a // a ∈ HighestWeightData.positiveRoots}),
    ∀ (k : Fin 16),
    let r := reducePacked 100
      (shiftLabel (label d).get a.1 ((k : Nat) + 1))
    (∀ i : Fin 8, 0 ≤ r i) ∧
      IndexedStatement r ∧
      (k = 15 → ∀ j : Fin 40, r ≠ (label j).get)

end Submission.TensorShiftCertificate
