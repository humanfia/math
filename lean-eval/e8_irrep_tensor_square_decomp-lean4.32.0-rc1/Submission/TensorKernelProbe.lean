import Submission.E8OrbitData
import Submission.TensorSquareData

namespace Submission.TensorKernelProbe

open Submission.E8OrbitData Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

deriving instance Inhabited for TensorSquareData.SummandDatum

def add (p q : PackedLabel) : PackedLabel :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3,
    p.c4 + q.c4, p.c5 + q.c5, p.c6 + q.c6, p.c7 + q.c7⟩

def sub (p q : PackedLabel) : PackedLabel :=
  ⟨p.c0 - q.c0, p.c1 - q.c1, p.c2 - q.c2, p.c3 - q.c3,
    p.c4 - q.c4, p.c5 - q.c5, p.c6 - q.c6, p.c7 - q.c7⟩

def simpleRoot (i : Fin 8) : PackedLabel :=
  PackedLabel.ofLabel fun j => CartanMatrix.E₈ i j

def multiplicity (p : PackedLabel) : Nat :=
  let i := orbitMap.getD (packedKey p) orbitNodes.size
  if h : i < orbitNodes.size then
    if orbitNodes[i].label == p then nodeMultiplicity orbitNodes[i] else 0
  else 0

def tensorMultiplicity (p : PackedLabel) : Nat :=
  orbitNodes.foldl
    (fun total node =>
      total + nodeMultiplicity node * multiplicity (sub p node.label)) 0

def candidatePacked (node : OrbitNode) : PackedLabel :=
  ⟨node.label.c0 + 1, node.label.c1, node.label.c2, node.label.c3,
    node.label.c4, node.label.c5, node.label.c6, node.label.c7 + 1⟩

def dominantAfterTarget (p : PackedLabel) : Bool :=
  0 ≤ p.c0 + 1 && 0 ≤ p.c1 && 0 ≤ p.c2 && 0 ≤ p.c3 &&
    0 ≤ p.c4 && 0 ≤ p.c5 && 0 ≤ p.c6 && 0 ≤ p.c7 + 1

def candidateNodes : Array OrbitNode :=
  orbitNodes.filter fun node => dominantAfterTarget node.label

def kernelDatum (node : OrbitNode) : Nat × Nat × Bool :=
  let p := candidatePacked node
  let source := tensorMultiplicity p
  let targets := ∑ i : Fin 8, tensorMultiplicity (add p (simpleRoot i))
  (source, targets, targets < source)

def candidateSeedCounts : Array Nat :=
  (Array.range 7).map fun s =>
    (candidateNodes.filter fun node => node.seed.val == s).size

def scale (n : Int) (p : PackedLabel) : PackedLabel :=
  ⟨n * p.c0, n * p.c1, n * p.c2, n * p.c3,
    n * p.c4, n * p.c5, n * p.c6, n * p.c7⟩

def prvTargetSum (p : PackedLabel) : Nat :=
  multiplicity (add p (scale 2 (simpleRoot 0))) +
    multiplicity (add p (simpleRoot 1)) +
    multiplicity (add p (simpleRoot 2)) +
    multiplicity (add p (simpleRoot 3)) +
    multiplicity (add p (simpleRoot 4)) +
    multiplicity (add p (simpleRoot 5)) +
    multiplicity (add p (simpleRoot 6)) +
    multiplicity (add p (scale 2 (simpleRoot 7)))

def prvBounds : Array (Nat × Nat × Bool) :=
  candidateNodes.map fun node =>
    let source := nodeMultiplicity node
    let targets := prvTargetSum node.label
    (source, targets, targets < source)

def packedOfNatArray (a : Array Nat) : PackedLabel :=
  ⟨a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!⟩

def tensorLabel (i : Nat) : PackedLabel :=
  packedOfNatArray (TensorSquareData.summands.getD i default).labels

def tensorCasimir (i : Nat) : Nat :=
  (TensorSquareData.summands.getD i default).casimir

def tensorHighestMultiplicity (i : Nat) : Nat :=
  (TensorSquareData.summands.getD i default).multiplicity

def tensorLabelIndex (p : PackedLabel) : Option Nat :=
  (Array.range 40).findIdx? fun i => tensorLabel i == p

def shiftedIndex (i : Nat) (a : E8RootSystem.Index) (k : Nat) : Option Nat :=
  tensorLabelIndex <|
    PackedLabel.ofLabel <|
      reducePacked 100 (shiftLabel (tensorLabel i).get a k)

def shiftedValue (i : Nat) (a : E8RootSystem.Index) (k : Nat) : Int :=
  ∑ j : Fin 8, E8RootSystem.simpleCoeff a j *
    shiftLabel (tensorLabel i).get a k j

def addRecurrenceTerm (i : Nat) (row : Array Int)
    (term : E8RootSystem.Index × Nat) : Array Int :=
  match shiftedIndex i term.1 (term.2 + 1) with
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
  (List.range 256).filterMap fun n =>
    let s : Fin 8 → Bool := fun i => n.testBit i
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

def recurrenceCoefficientMatrix : Array (Array Int) :=
  (Array.range 40).map recurrenceCoefficientRow

def recurrenceRhs (coefficients : Array (Array Int))
    (values : Array Int) (i : Nat) : Int :=
  let row := coefficients[i]!
  (Array.range 40).foldl (fun total j =>
    total + values[j]! * row[j]!) 0

def processCasimirLevel (coefficients : Array (Array Int))
    (highest : Nat) (level : Nat)
    (values : Array Int) : Array Int :=
  (Array.range 40).foldl (fun values i =>
    if tensorCasimir i = level then
      if i = highest then values.setIfInBounds i 1
      else
        let lhs := (tensorCasimir highest : Int) - tensorCasimir i
        if lhs ≤ 0 then values
        else values.setIfInBounds i
          (recurrenceRhs coefficients values i / lhs)
    else values) values

def simpleCharacterRow (coefficients : Array (Array Int))
    (highest : Nat) : Array Int :=
  (Array.range 341).foldl (fun values step =>
    processCasimirLevel coefficients highest (340 - step) values)
    (Array.replicate 40 0)

def simpleCharacterMatrix : Array (Array Int) :=
  let coefficients := recurrenceCoefficientMatrix
  (Array.range 40).map (simpleCharacterRow coefficients)

def candidateTensorMultiplicities : Array Nat :=
  (Array.range 40).map fun i => tensorMultiplicity (tensorLabel i)

def reconstructedTensorMultiplicities : Array Int :=
  let matrix := simpleCharacterMatrix
  (Array.range 40).map fun d =>
    (Array.range 40).foldl (fun total h =>
      total + tensorHighestMultiplicity h *
        (matrix[h]!)[d]!) 0

#eval candidateTensorMultiplicities

end Submission.TensorKernelProbe
