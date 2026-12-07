import Submission.E8WeylReduce
import Submission.TensorCharacterData
import Submission.TensorCoefficientData
import Submission.TensorSquareData

namespace Submission.TensorRecurrenceData

open Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

deriving instance Inhabited for TensorSquareData.SummandDatum

def packedOfNatArray (a : Array Nat) : PackedLabel :=
  ⟨a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!⟩

def label (i : Nat) : PackedLabel :=
  packedOfNatArray (TensorSquareData.summands.getD i default).labels

def casimir (i : Nat) : Nat :=
  (TensorSquareData.summands.getD i default).casimir

def expectedHighestMultiplicity (i : Nat) : Nat :=
  (TensorSquareData.summands.getD i default).multiplicity

def labelIndex : PackedLabel → Option Nat
  | ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ => some 0
  | ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ => some 1
  | ⟨0, 0, 0, 0, 0, 1, 1, 0⟩ => some 2
  | ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ => some 3
  | ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ => some 4
  | ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ => some 5
  | ⟨1, 0, 0, 0, 0, 1, 0, 0⟩ => some 6
  | ⟨0, 0, 1, 0, 0, 0, 1, 0⟩ => some 7
  | ⟨0, 0, 0, 0, 1, 0, 0, 1⟩ => some 8
  | ⟨1, 0, 0, 0, 0, 0, 0, 2⟩ => some 9
  | ⟨0, 1, 0, 0, 0, 0, 0, 1⟩ => some 10
  | ⟨2, 0, 0, 0, 0, 0, 0, 0⟩ => some 11
  | ⟨1, 0, 0, 0, 0, 0, 1, 0⟩ => some 12
  | ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ => some 13
  | ⟨1, 0, 0, 0, 0, 0, 0, 3⟩ => some 14
  | ⟨1, 1, 0, 0, 0, 0, 0, 1⟩ => some 15
  | ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ => some 16
  | ⟨0, 0, 0, 0, 0, 0, 0, 3⟩ => some 17
  | ⟨3, 0, 0, 0, 0, 0, 0, 0⟩ => some 18
  | ⟨2, 0, 0, 0, 0, 0, 0, 2⟩ => some 19
  | ⟨0, 2, 0, 0, 0, 0, 0, 0⟩ => some 20
  | ⟨0, 0, 0, 0, 0, 0, 1, 2⟩ => some 21
  | ⟨2, 0, 0, 0, 0, 0, 1, 0⟩ => some 22
  | ⟨0, 0, 0, 0, 0, 1, 0, 1⟩ => some 23
  | ⟨0, 1, 0, 0, 0, 0, 1, 0⟩ => some 24
  | ⟨1, 0, 0, 0, 0, 0, 0, 1⟩ => some 25
  | ⟨1, 0, 1, 0, 0, 0, 0, 0⟩ => some 26
  | ⟨0, 0, 0, 0, 0, 1, 0, 2⟩ => some 27
  | ⟨0, 0, 0, 0, 0, 0, 1, 1⟩ => some 28
  | ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ => some 29
  | ⟨0, 0, 0, 0, 0, 0, 0, 2⟩ => some 30
  | ⟨2, 0, 0, 0, 0, 0, 0, 1⟩ => some 31
  | ⟨1, 1, 0, 0, 0, 0, 0, 0⟩ => some 32
  | ⟨0, 0, 0, 0, 0, 0, 2, 0⟩ => some 33
  | ⟨0, 0, 1, 0, 0, 0, 0, 2⟩ => some 34
  | ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ => some 35
  | ⟨1, 0, 0, 0, 0, 0, 1, 1⟩ => some 36
  | ⟨0, 0, 0, 0, 0, 0, 0, 4⟩ => some 37
  | ⟨0, 1, 0, 0, 0, 0, 0, 2⟩ => some 38
  | ⟨0, 0, 1, 0, 0, 0, 0, 1⟩ => some 39
  | _ => none

def shiftedIndex (i : Nat) (a : E8RootSystem.Index) (k : Nat) : Option Nat :=
  labelIndex <| PackedLabel.ofLabel <|
    reducePacked 100 (shiftLabel (label i).get a (k + 1))

def shiftedValue (i : Nat) (a : E8RootSystem.Index) (k : Nat) : Int :=
  ∑ j : Fin 8, E8RootSystem.simpleCoeff a j *
    shiftLabel (label i).get a k j

def addRecurrenceTerm (i : Nat) (row : Array Int)
    (term : E8RootSystem.Index × Nat) : Array Int :=
  match shiftedIndex i term.1 term.2 with
  | none => row
  | some j =>
      row.setIfInBounds j
        (row[j]! + 2 * shiftedValue i term.1 (term.2 + 1))

def pairIndices : List E8RootSystem.Index :=
  (List.finRange 8).flatMap fun i =>
    (List.finRange 8).flatMap fun j =>
      if hij : i < j then
        [false, true].flatMap fun si =>
          [false, true].map fun sj =>
            .inl ⟨i, j, hij, si, sj⟩
      else []

def halfIndices : List E8RootSystem.Index :=
  (List.finRange 256).filterMap fun n =>
    let s : Fin 8 → Bool := fun i => n.val.testBit i
    if h : Even ((Finset.univ.filter fun i => s i = false).card) then
      some (.inr ⟨s, h⟩)
    else none

def positiveRootArray : Array E8RootSystem.Index :=
  ((pairIndices ++ halfIndices).filter fun a =>
    decide (a ∈ HighestWeightData.positiveRoots)).toArray

def recurrenceCoefficientRow (i : Nat) : Array Int :=
  positiveRootArray.foldl (fun row a =>
    (Array.range 16).foldl (fun row k =>
      addRecurrenceTerm i row (a, k)) row)
    (Array.replicate 40 0)

def computedRecurrenceCoefficientMatrix : Array (Array Int) :=
  (Array.range 40).map recurrenceCoefficientRow

def recurrenceCoefficientMatrix : Array (Array Int) :=
  TensorCoefficientData.matrix

def recurrenceRhs (coefficients : Array (Array Int))
    (values : Array Int) (i : Nat) : Int :=
  let row := coefficients[i]!
  (Array.range 40).foldl (fun total j =>
    total + values[j]! * row[j]!) 0

def processCasimirLevel (coefficients : Array (Array Int))
    (highest : Nat) (level : Nat)
    (values : Array Int) : Array Int :=
  (Array.range 40).foldl (fun values i =>
    if casimir i = level then
      if i = highest then values.setIfInBounds i 1
      else
        let lhs := (casimir highest : Int) - casimir i
        if lhs ≤ 0 then values
        else values.setIfInBounds i
          (recurrenceRhs coefficients values i / lhs)
    else values) values

def simpleCharacterRow (coefficients : Array (Array Int))
    (highest : Nat) : Array Int :=
  (Array.range 341).foldl (fun values step =>
    processCasimirLevel coefficients highest (340 - step) values)
    (Array.replicate 40 0)

def computedSimpleCharacterMatrix : Array (Array Int) :=
  let coefficients := recurrenceCoefficientMatrix
  (Array.range 40).map (simpleCharacterRow coefficients)

def simpleCharacterMatrix : Array (Array Int) :=
  TensorCharacterData.matrix

def reconstructedTensorMultiplicities : Array Int :=
  let matrix := simpleCharacterMatrix
  (Array.range 40).map fun d =>
    (Array.range 40).foldl (fun total h =>
      total + expectedHighestMultiplicity h * (matrix[h]!)[d]!) 0

def expectedTensorMultiplicities : Array Int :=
  #[51093000, 56442, 20, 681674, 1476224, 6457248, 1130, 4, 100,
    56574, 306544, 306579, 133780, 98530929, 46, 26, 360, 134358,
    14, 1, 105, 3374, 2, 22922, 3264, 3121214, 112, 10, 681898,
    13097184, 6457787, 3304, 22932, 8868, 2, 26086074, 358, 175,
    1148, 8894]

end Submission.TensorRecurrenceData
