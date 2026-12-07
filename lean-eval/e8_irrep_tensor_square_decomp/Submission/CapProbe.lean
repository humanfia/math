import Submission.E8OrbitData

namespace Submission.CapProbe

open Submission.E8OrbitData Submission.E8WeylReduce

def dominantAfterTarget (p : PackedLabel) : Bool :=
  0 ≤ p.c0 + 1 && 0 ≤ p.c1 && 0 ≤ p.c2 && 0 ≤ p.c3 &&
    0 ≤ p.c4 && 0 ≤ p.c5 && 0 ≤ p.c6 && 0 ≤ p.c7 + 1

def candidateNodes : Array OrbitNode :=
  orbitNodes.filter fun node => dominantAfterTarget node.label

def candidateLabel (node : OrbitNode) : Array Nat :=
  #[(node.label.c0 + 1).toNat, node.label.c1.toNat,
    node.label.c2.toNat, node.label.c3.toNat, node.label.c4.toNat,
    node.label.c5.toNat, node.label.c6.toNat,
    (node.label.c7 + 1).toNat]

def caps : Array (Array Nat × Nat) :=
  candidateNodes.map fun node => (candidateLabel node, nodeMultiplicity node)

def add (p q : PackedLabel) : PackedLabel :=
  ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.c3 + q.c3,
    p.c4 + q.c4, p.c5 + q.c5, p.c6 + q.c6, p.c7 + q.c7⟩

def scale (n : Int) (p : PackedLabel) : PackedLabel :=
  ⟨n * p.c0, n * p.c1, n * p.c2, n * p.c3,
    n * p.c4, n * p.c5, n * p.c6, n * p.c7⟩

def simpleRoot (i : Fin 8) : PackedLabel :=
  PackedLabel.ofLabel fun j => CartanMatrix.E₈ i j

def multiplicity (p : PackedLabel) : Nat :=
  let i := orbitMap.getD (packedKey p) orbitNodes.size
  if h : i < orbitNodes.size then
    if orbitNodes[i].label == p then nodeMultiplicity orbitNodes[i] else 0
  else 0

def prvTargetSum (p : PackedLabel) : Nat :=
  multiplicity (add p (scale 2 (simpleRoot 0))) +
    multiplicity (add p (simpleRoot 1)) +
    multiplicity (add p (simpleRoot 2)) +
    multiplicity (add p (simpleRoot 3)) +
    multiplicity (add p (simpleRoot 4)) +
    multiplicity (add p (simpleRoot 5)) +
    multiplicity (add p (simpleRoot 6)) +
    multiplicity (add p (scale 2 (simpleRoot 7)))

def prvBounds : Array (Array Nat × Nat × Nat × Bool) :=
  candidateNodes.map fun node =>
    let source := nodeMultiplicity node
    let targets := prvTargetSum node.label
    (candidateLabel node, source, targets, targets < source)

#eval prvBounds

end Submission.CapProbe
