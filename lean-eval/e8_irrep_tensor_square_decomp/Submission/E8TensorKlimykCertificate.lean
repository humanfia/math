import Submission.E8OrbitData
import Submission.TargetTensorKlimykData

namespace Submission.E8TensorKlimykCertificate

open Submission.E8OrbitData Submission.E8WeylReduce
open Submission.TargetTensorKlimykData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

deriving instance Inhabited for KlimykDatum

def firstNonpositive (p : PackedLabel) : Option (Fin 8) :=
  if p.c0 ≤ 0 then some 0
  else if p.c1 ≤ 0 then some 1
  else if p.c2 ≤ 0 then some 2
  else if p.c3 ≤ 0 then some 3
  else if p.c4 ≤ 0 then some 4
  else if p.c5 ≤ 0 then some 5
  else if p.c6 ≤ 0 then some 6
  else if p.c7 ≤ 0 then some 7
  else none

/-- Move an integral weight into the strictly dominant chamber.  The sign is
the parity of the simple reflections used; a wall point contributes zero. -/
def dotReduce : Nat → PackedLabel → Option (PackedLabel × Int)
  | 0, _ => none
  | fuel + 1, p =>
      match firstNonpositive p with
      | none => some (p, 1)
      | some i =>
          if p.get i = 0 then none
          else
            (dotReduce fuel (p.reflect i)).map fun result =>
              (result.1, -result.2)

def addTargetRho (p : PackedLabel) : PackedLabel where
  c0 := p.c0 + 2
  c1 := p.c1 + 1
  c2 := p.c2 + 1
  c3 := p.c3 + 1
  c4 := p.c4 + 1
  c5 := p.c5 + 1
  c6 := p.c6 + 1
  c7 := p.c7 + 2

def subtractRho (p : PackedLabel) : PackedLabel where
  c0 := p.c0 - 1
  c1 := p.c1 - 1
  c2 := p.c2 - 1
  c3 := p.c3 - 1
  c4 := p.c4 - 1
  c5 := p.c5 - 1
  c6 := p.c6 - 1
  c7 := p.c7 - 1

def transform (p : PackedLabel) : Option (PackedLabel × Int) :=
  (dotReduce 100 (addTargetRho p)).map fun result =>
    (subtractRho result.1, result.2)

def packedOfNatArray (a : Array Nat) : PackedLabel where
  c0 := a[0]!
  c1 := a[1]!
  c2 := a[2]!
  c3 := a[3]!
  c4 := a[4]!
  c5 := a[5]!
  c6 := a[6]!
  c7 := a[7]!

def expectedRows : Array KlimykDatum :=
  rows.toArray

def outputEntries : Array (PackedKey × Nat) :=
  (Array.range expectedRows.size).map fun i =>
    (packedKey (packedOfNatArray expectedRows[i]!.labels), i)

def outputMap : Std.TreeMap PackedKey Nat :=
  Std.TreeMap.ofArray outputEntries

def zeroTable : Array (Array Int) :=
  Array.replicate expectedRows.size (Array.replicate 7 0)

/-- Column of `TargetTensorKlimykData.characterMultiplicities` associated to
an orbit seed.  The orbit search starts with dominant weights in increasing
ambient-label order, whereas the character table lists them in the
Freudenthal-recurrence order. -/
def characterIndex : Fin 7 → Fin 7 :=
  ![6, 5, 2, 3, 1, 4, 0]

def addContribution (table : Array (Array Int)) (node : OrbitNode) :
    Array (Array Int) :=
  match transform node.label with
  | none => table
  | some (label, sign) =>
      let rowIndex := outputMap.getD (packedKey label) expectedRows.size
      let row := table[rowIndex]!
      let column := (characterIndex node.seed : Nat)
      let row := row.setIfInBounds column (row[column]! + sign)
      table.setIfInBounds rowIndex row

def computedCoefficients : Array (Array Int) :=
  orbitNodes.foldl addContribution zeroTable

def expectedCoefficients : Array (Array Int) :=
  expectedRows.map KlimykDatum.coefficients

def outputCovered (node : OrbitNode) : Bool :=
  match transform node.label with
  | none => true
  | some (label, _) =>
      let rowIndex := outputMap.getD (packedKey label) expectedRows.size
      rowIndex < expectedRows.size &&
        packedOfNatArray expectedRows[rowIndex]!.labels == label

def allOutputsCovered : Bool :=
  orbitNodes.all outputCovered

end Submission.E8TensorKlimykCertificate
