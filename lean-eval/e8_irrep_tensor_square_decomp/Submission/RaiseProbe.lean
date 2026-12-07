import Submission.TensorRecurrenceData

namespace Submission.RaiseProbe

open Submission.E8WeylReduce Submission.TensorRecurrenceData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raiseLabel (d : Nat) (i : Fin 8) : PackedLabel :=
  PackedLabel.ofLabel <|
    reducePacked 100 fun j =>
      (label d).get j + CartanMatrix.E₈ i j

def raiseIndex (d : Nat) (i : Fin 8) : Option Nat :=
  labelIndex (raiseLabel d i)

def expected (d : Nat) : Nat :=
  (expectedTensorMultiplicities[d]!).toNat

def targetSum (d : Nat) : Nat :=
  ∑ i : Fin 8,
    match raiseIndex d i with
    | none => 0
    | some j => expected j

def bounds : Array (Nat × Nat × Bool × Array (Option Nat)) :=
  (Array.range 40).map fun d =>
    (expected d, targetSum d, targetSum d < expected d,
      Array.ofFn fun i : Fin 8 => raiseIndex d i)

#eval bounds

end Submission.RaiseProbe
