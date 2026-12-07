import Submission.E8WeylReduce
import Submission.E8OrbitLookup
import Submission.E8OrbitPackedLookup

namespace Submission.E8OrbitData

open Submission.AmbientTriple
open Submission.E8WeightLabels Submission.E8WeylReduce

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

deriving instance Inhabited for PackedLabel

structure PackedKey where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving Ord

@[reducible] def smallNatEq : Nat → Nat → Bool
  | 0, 0 => true
  | _ + 1, 0 => false
  | 0, _ + 1 => false
  | a + 1, b + 1 => smallNatEq a b

theorem smallNatEq_eq_decide (a b : Nat) :
    smallNatEq a b = decide (a = b) := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a ih =>
      cases b with
      | zero => rfl
      | succ b => simpa only [Nat.succ.injEq] using ih b

@[reducible] def intEqFast : Int → Int → Bool
  | .ofNat a, .ofNat b => smallNatEq a b
  | .negSucc a, .negSucc b => smallNatEq a b
  | _, _ => false

theorem intEqFast_eq_decide (a b : Int) :
    intEqFast a b = decide (a = b) := by
  cases a <;> cases b <;> simp [intEqFast, smallNatEq_eq_decide]

@[reducible] def packedLabelEqFast (p q : PackedLabel) : Bool :=
  intEqFast p.c0 q.c0 &&
    (intEqFast p.c1 q.c1 &&
      (intEqFast p.c2 q.c2 &&
        (intEqFast p.c3 q.c3 &&
          (intEqFast p.c4 q.c4 &&
            (intEqFast p.c5 q.c5 &&
              (intEqFast p.c6 q.c6 && intEqFast p.c7 q.c7))))))

theorem packedLabelEqFast_eq_decide (p q : PackedLabel) :
    packedLabelEqFast p q = decide (p = q) := by
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  rcases q with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  simp [packedLabelEqFast, intEqFast_eq_decide, PackedLabel.mk.injEq]

@[reducible] def fin7EqFast (a b : Fin 7) : Bool :=
  smallNatEq a.val b.val

theorem fin7EqFast_eq_decide (a b : Fin 7) :
    fin7EqFast a b = decide (a = b) := by
  simp [fin7EqFast, smallNatEq_eq_decide, Fin.ext_iff]

@[reducible] def packedKey (p : PackedLabel) : PackedKey :=
  ⟨p.c0, p.c1, p.c2, p.c3, p.c4, p.c5, p.c6, p.c7⟩

theorem packedKey_injective : Function.Injective packedKey := by
  intro p q h
  rcases p with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  rcases q with ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩
  simp only [packedKey, PackedKey.mk.injEq] at h
  simp_all

@[reducible] def packedKeyCode (p : PackedKey) : Nat :=
  (p.c0 + 4).toNat +
    16 * (p.c1 + 4).toNat +
    256 * (p.c2 + 4).toNat +
    4096 * (p.c3 + 4).toNat +
    65536 * (p.c4 + 4).toNat +
    1048576 * (p.c5 + 4).toNat +
    16777216 * (p.c6 + 4).toNat +
    268435456 * (p.c7 + 4).toNat

structure OrbitMap where
  size : Nat

namespace OrbitMap

@[reducible] def getD (_map : OrbitMap) (key : PackedKey) (fallback : Nat) : Nat :=
  E8OrbitLookup.lookup key.c0 key.c1 key.c2 key.c3
    key.c4 key.c5 key.c6 key.c7 fallback

end OrbitMap

structure OrbitNode where
  label : PackedLabel
  seed : Fin 7
  parent : Option (Nat × Fin 8)
deriving Inhabited

@[reducible] def reflectPackedFast : Fin 8 → PackedLabel → PackedLabel :=
  ![
    fun p => ⟨-p.c0, p.c1, p.c2 + p.c0, p.c3,
      p.c4, p.c5, p.c6, p.c7⟩,
    fun p => ⟨p.c0, -p.c1, p.c2, p.c3 + p.c1,
      p.c4, p.c5, p.c6, p.c7⟩,
    fun p => ⟨p.c0 + p.c2, p.c1, -p.c2, p.c3 + p.c2,
      p.c4, p.c5, p.c6, p.c7⟩,
    fun p => ⟨p.c0, p.c1 + p.c3, p.c2 + p.c3, -p.c3,
      p.c4 + p.c3, p.c5, p.c6, p.c7⟩,
    fun p => ⟨p.c0, p.c1, p.c2, p.c3 + p.c4,
      -p.c4, p.c5 + p.c4, p.c6, p.c7⟩,
    fun p => ⟨p.c0, p.c1, p.c2, p.c3,
      p.c4 + p.c5, -p.c5, p.c6 + p.c5, p.c7⟩,
    fun p => ⟨p.c0, p.c1, p.c2, p.c3,
      p.c4, p.c5 + p.c6, -p.c6, p.c7 + p.c6⟩,
    fun p => ⟨p.c0, p.c1, p.c2, p.c3,
      p.c4, p.c5, p.c6 + p.c7, -p.c7⟩
  ]

theorem reflectPackedFast_eq_reflect (i : Fin 8) (p : PackedLabel) :
    reflectPackedFast i p = p.reflect i := by
  fin_cases i <;>
    rcases p with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ <;>
    simp [reflectPackedFast, PackedLabel.reflect, PackedLabel.ofLabel,
      PackedLabel.get, E8WeightLabels.reflectLabel, CartanMatrix.E₈] <;>
    ring

structure OrbitState where
  seen : OrbitMap
  nodes : Array OrbitNode
  head : Nat

@[reducible] def expectedMultiplicities : Fin 10 → Nat :=
  ![1407, 455, 7, 0, 34, 0, 0, 7, 133, 1]

@[reducible] def seedIndex : Fin 7 → Fin 10 := ![0, 1, 2, 4, 7, 8, 9]

@[reducible] def seedLabel (seed : Fin 7) : PackedLabel :=
  PackedLabel.ofLabel (ambientLabel (seedIndex seed))

@[reducible] def seedLabelFast : Fin 7 → PackedLabel :=
  ![
    ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 1⟩,
    ⟨0, 0, 0, 0, 0, 0, 0, 2⟩,
    ⟨0, 0, 0, 0, 0, 0, 1, 0⟩,
    ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 0, 0, 1⟩
  ]

theorem seedLabelFast_eq_seedLabel (seed : Fin 7) :
    seedLabelFast seed = seedLabel seed := by
  fin_cases seed <;> rfl

@[reducible] def packedNibble (p shift : Nat) : Nat :=
  (p / (2 ^ shift)) % 16

@[reducible] def packedCoordinate (p shift : Nat) : Int :=
  (packedNibble p shift : Int) - 4

@[reducible] def fin7OfNat : Nat → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | _ => 6

@[reducible] def fin8OfNat : Nat → Fin 8
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | _ => 7

@[reducible] def decodeOrbitNode (p : Nat) : OrbitNode :=
  ⟨⟨packedCoordinate p 0,
      packedCoordinate p 4,
      packedCoordinate p 8,
      packedCoordinate p 12,
      packedCoordinate p 16,
      packedCoordinate p 20,
      packedCoordinate p 24,
      packedCoordinate p 28⟩,
    fin7OfNat ((p / (2 ^ 32)) % 8),
    if (p / (2 ^ 54)) % 2 = 0 then none else
      some ((p / (2 ^ 35)) % 65536,
        fin8OfNat ((p / (2 ^ 51)) % 8))⟩

@[reducible] def orbitSeedPacked : Array Nat := #[
  1145324612,
  5708727364,
  10272130116,
  14047003716,
  18325193812,
  22620161093,
  27183563845
]

@[reducible] def orbitPacked : Array Nat :=
  (Array.range 56881).map fun index =>
    E8OrbitPackedLookup.lookup index 0

@[reducible] def orbitTailPacked : Array Nat :=
  orbitPacked.extract 7 56881

def orbitNodes : Array OrbitNode :=
  orbitPacked.map decodeOrbitNode

@[reducible] def orbitMap : OrbitMap where
  size := 56881

def orbitState : OrbitState where
  seen := orbitMap
  nodes := orbitNodes
  head := orbitNodes.size

abbrev OrbitIndex := Fin orbitNodes.size

def orbitLabel (i : OrbitIndex) : PackedLabel := orbitNodes[i].label

def nodeMultiplicity (node : OrbitNode) : Nat :=
  expectedMultiplicities (seedIndex node.seed)

def orbitMultiplicity (i : OrbitIndex) : Nat :=
  nodeMultiplicity orbitNodes[i]

def orbitSum : Nat :=
  ∑ i : OrbitIndex, orbitMultiplicity i

@[reducible] def reflectedPresentCore (map : OrbitMap) (nodeCount : Nat)
    (nodeAt : Nat → OrbitNode)
    (reflectLabel : Fin 8 → PackedLabel → PackedLabel)
    (labelEq : PackedLabel → PackedLabel → Bool)
    (p : PackedLabel) (i : Fin 8) : Bool :=
  let q := reflectLabel i p
  let index := map.getD (packedKey q) nodeCount
  index < nodeCount && labelEq (nodeAt index).label q

@[reducible] def closedNodeCore (map : OrbitMap) (nodeCount : Nat)
    (nodeAt : Nat → OrbitNode)
    (reflectLabel : Fin 8 → PackedLabel → PackedLabel)
    (labelEq : PackedLabel → PackedLabel → Bool)
    (node : OrbitNode) : Bool :=
  reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 0 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 1 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 2 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 3 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 4 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 5 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 6 &&
    reflectedPresentCore map nodeCount nodeAt reflectLabel labelEq node.label 7

def reflectedPresent (map : OrbitMap) (nodes : Array OrbitNode)
    (p : PackedLabel) (i : Fin 8) : Bool :=
  reflectedPresentCore map nodes.size (fun index => nodes[index]!)
    (fun j q => q.reflect j) (fun q r => decide (q = r)) p i

def closedNode (map : OrbitMap) (nodes : Array OrbitNode)
    (node : OrbitNode) : Bool :=
  closedNodeCore map nodes.size (fun index => nodes[index]!)
    (fun i p => p.reflect i) (fun p q => decide (p = q)) node

def orbitClosed : Bool :=
  let state := orbitState
  state.nodes.all (closedNode state.seen state.nodes)

@[reducible] def validIndexCore (map : OrbitMap) (nodeCount : Nat)
    (nodeAt : Nat → OrbitNode)
    (seedFor : Fin 7 → PackedLabel)
    (reflectLabel : Fin 8 → PackedLabel → PackedLabel)
    (labelEq : PackedLabel → PackedLabel → Bool)
    (seedEq : Fin 7 → Fin 7 → Bool)
    (index : Nat) : Bool :=
  if index < nodeCount then
    let node := nodeAt index
    map.getD (packedKey node.label) nodeCount == index &&
      match node.parent with
      | none =>
          labelEq node.label (seedFor node.seed)
      | some (parent, i) =>
          parent < index && parent < nodeCount &&
            map.getD (packedKey (nodeAt parent).label) nodeCount == parent &&
            labelEq node.label (reflectLabel i (nodeAt parent).label) &&
            seedEq node.seed (nodeAt parent).seed
  else false

def validIndex (map : OrbitMap) (nodes : Array OrbitNode)
    (index : Nat) : Bool :=
  validIndexCore map nodes.size (fun i => nodes[i]!)
    seedLabel (fun i p => p.reflect i)
    (fun p q => decide (p = q)) (fun s t => decide (s = t)) index

@[reducible] def packedNodeAt (index : Nat) : OrbitNode :=
  if index < 56881 then
    decodeOrbitNode (E8OrbitPackedLookup.lookup index 0)
  else
    default

@[reducible] def validPackedIndex (index : Nat) : Bool :=
  validIndexCore orbitMap 56881 packedNodeAt seedLabelFast
    reflectPackedFast packedLabelEqFast fin7EqFast index

@[reducible] def closedPackedIndex (index : Nat) : Bool :=
  closedNodeCore orbitMap 56881 packedNodeAt
    reflectPackedFast packedLabelEqFast (packedNodeAt index)

def orbitEntriesValid : Bool :=
  let state := orbitState
  (Array.range state.nodes.size).all (validIndex state.seen state.nodes)

def seedPresent (nodes : Array OrbitNode) (s : Fin 7) : Bool :=
  let index := (s : Nat)
  index < nodes.size && nodes[index]!.label == seedLabel s

def orbitSeedsPresent : Bool :=
  seedPresent orbitNodes 0 &&
    seedPresent orbitNodes 1 &&
    seedPresent orbitNodes 2 &&
    seedPresent orbitNodes 3 &&
    seedPresent orbitNodes 4 &&
    seedPresent orbitNodes 5 &&
    seedPresent orbitNodes 6

def orbitSummary :=
  (orbitState.head, orbitNodes.size, orbitMap.size, orbitSum,
    orbitClosed, orbitEntriesValid, orbitSeedsPresent)

end Submission.E8OrbitData
