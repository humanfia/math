import Submission.E8OrbitData
import Submission.TensorSquareData

namespace Submission.TensorCandidateData

open Submission.E8OrbitData Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Whether adding the target highest weight `ω₁ + ω₈` to a target weight
produces a dominant weight. -/
def dominantAfterTarget (p : PackedLabel) : Bool :=
  0 ≤ p.c0 + 1 && 0 ≤ p.c1 && 0 ≤ p.c2 && 0 ≤ p.c3 &&
    0 ≤ p.c4 && 0 ≤ p.c5 && 0 ≤ p.c6 && 0 ≤ p.c7 + 1

/-- The target weights which can contribute highest weights to its tensor
square. -/
def candidateNodes : Array OrbitNode :=
  orbitNodes.filter fun node => dominantAfterTarget node.label

/-- The dominant Dynkin label obtained from a candidate target weight. -/
def candidateLabel (node : OrbitNode) : Array Nat :=
  #[ (node.label.c0 + 1).toNat, node.label.c1.toNat,
    node.label.c2.toNat, node.label.c3.toNat, node.label.c4.toNat,
    node.label.c5.toNat, node.label.c6.toNat,
    (node.label.c7 + 1).toNat ]

def candidateLabels : List (Array Nat) :=
  candidateNodes.toList.map candidateLabel

def tensorLabels : List (Array Nat) :=
  TensorSquareData.summands.map TensorSquareData.SummandDatum.labels

theorem candidateNodes_size : candidateNodes.size = 40 := by
  rfl

end Submission.TensorCandidateData
