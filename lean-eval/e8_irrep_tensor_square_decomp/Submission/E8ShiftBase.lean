import Submission.E8WeylReduce

namespace Submission.E8ShiftCertificate

open Submission.E8WeightLabels Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev ShiftedStatement (d : Fin 10) : Prop :=
  ∀ (a : E8RootSystem.Index),
    a ∈ HighestWeightData.positiveRoots →
    ∀ (k : ℕ), k < 8 →
    let r := reducePacked 100 (shiftLabel (ambientLabel d) a (k + 1))
    (∀ i : Fin 8, 0 ≤ r i) ∧
      (k = 7 → ∀ n : Fin 10, r ≠ ambientLabel n)

end Submission.E8ShiftCertificate
