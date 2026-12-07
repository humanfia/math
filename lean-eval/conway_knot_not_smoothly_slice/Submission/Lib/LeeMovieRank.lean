-- Adapted from: here:root
import Submission.Lib.RibbonPresentation

/-! Two filtered orientation-coordinate ranks for the normalized Lee cube of a braid diagram.

The nonempty-word cube below generalizes `Submission.Lib.BraidLee` to intermediate link
diagrams. Its types and matrix coefficients reduce to those of that module on a knot braid.
For an empty word the degree-zero group is the tensor power indexed by the strands.
-/

namespace Submission.Lib.LeeMovieRank

open Submission.Lib.RibbonPresentation

noncomputable section

abbrev Crossing (d : Diagram) := Fin d.word.length
abbrev Node (d : Diagram) := Crossing d × Fin d.strands
abbrev Resolution (d : Diagram) := Crossing d → Bool

def oriented (d : Diagram) : Resolution d := fun j => decide (d.word[j] < 0)

def nextLevel {d : Diagram} (j : Crossing d) : ℕ := (j.val + 1) % d.word.length

def atCrossing {d : Diagram} (j : Crossing d) (k : Fin d.strands) : Prop :=
  k.val + 1 = d.word[j].natAbs ∨ k.val = d.word[j].natAbs

/-- The same cyclically ordered resolution graph as in BraidLee for a nonempty word. -/
def joined {d : Diagram} (s : Resolution d) (p q : Node d) : Prop :=
  ∃ j : Crossing d,
    let vertical := s j = oriented d j
    (p.1 = j ∧ q.1.val = nextLevel j ∧ p.2 = q.2 ∧ (vertical ∨ ¬ atCrossing j p.2)) ∨
    (¬ vertical ∧ p.2.val + 1 = d.word[j].natAbs ∧ q.2.val = d.word[j].natAbs ∧
      ((p.1 = j ∧ q.1 = j) ∨ (p.1.val = nextLevel j ∧ q.1.val = nextLevel j)))

abbrev Circle {d : Diagram} (s : Resolution d) := Quot (joined s)
abbrev Enhancement (d : Diagram) := (s : Resolution d) × (Circle s → Bool)

def circleOf {d : Diagram} (s : Resolution d) (p : Node d) : Circle s := Quot.mk _ p

def ones {d : Diagram} (s : Resolution d) : ℕ := Nat.card {j : Crossing d // s j = true}

def xCount {d : Diagram} (a : Enhancement d) : ℕ := Nat.card {c : Circle a.1 // a.2 c = true}

def homDegree {d : Diagram} (a : Enhancement d) : ℤ :=
  (ones a.1 : ℤ) - d.word.countP (· < 0)

def quantumDegree {d : Diagram} (a : Enhancement d) : ℤ :=
  (Nat.card (Circle a.1) : ℤ) - 2 * (xCount a : ℤ) + (ones a.1 : ℤ) +
    (d.word.countP (· > 0) : ℤ) - 2 * (d.word.countP (· < 0) : ℤ)

def incident {d : Diagram} (j : Crossing d) (p : Node d) : Prop :=
  (p.1 = j ∨ p.1.val = nextLevel j) ∧ atCrossing j p.2

def saddleLabels {d : Diagram} (j : Crossing d) (a z : Enhancement d) : Prop :=
  (∀ p : Node d, (∀ q : Node d, incident j q → circleOf a.1 p ≠ circleOf a.1 q) →
    a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p)) ∧
  ((Nat.card (Circle a.1) = Nat.card (Circle z.1) + 1 ∧ xCount a % 2 = xCount z % 2) ∨
    (Nat.card (Circle z.1) = Nat.card (Circle a.1) + 1 ∧ xCount a % 2 ≠ xCount z % 2))

def cubeEdge {d : Diagram} (j : Crossing d) (s t : Resolution d) : Prop :=
  s j = false ∧ t j = true ∧ ∀ k ≠ j, s k = t k

def coefficient {d : Diagram} (a z : Enhancement d) : ℚ := by
  classical
  exact ∑ j : Crossing d,
    if cubeEdge j a.1 z.1 ∧ saddleLabels j a z then
      (-1 : ℚ) ^ Nat.card {k : Crossing d // k < j ∧ a.1 k = true}
    else 0

abbrev Basis (d : Diagram) (i : ℤ) := {a : Enhancement d // homDegree a = i}
abbrev Chain (d : Diagram) (i : ℤ) := Basis d i → ℚ

local instance basisFintype (d : Diagram) (i : ℤ) : Fintype (Basis d i) := Fintype.ofFinite _

/-- Ordinary cycles kill the outgoing differential. Dual cycles annihilate the incoming image. -/
def cycles (d : Diagram) (dual : Bool) : Submodule ℚ (Chain d 0) :=
  if dual then
    let incoming : Matrix (Basis d 0) (Basis d (-1)) ℚ := fun z a => coefficient a.val z.val
    incoming.transpose.mulVecLin.ker
  else
    let outgoing : Matrix (Basis d 1) (Basis d 0) ℚ := fun z a => coefficient a.val z.val
    outgoing.mulVecLin.ker

/-- The two alternating evaluations on a tensor of strand labels. -/
def character {n : ℕ} (opposite : Bool) (label : Fin n → Bool) : ℚ :=
  ∏ k : Fin n, if label k && (k.val + opposite.toNat) % 2 == 1 then -1 else 1

/-- An orientation coordinate uses only the vertical resolution, with one circle per strand. -/
def orientationRows (d : Diagram) (h : 0 < d.word.length) : Matrix Bool (Basis d 0) ℚ := by
  classical
  exact fun opposite a =>
    if a.val.1 = oriented d then
      character opposite (fun k => a.val.2 (circleOf a.val.1 (⟨0, h⟩, k)))
    else 0

/-- Take the image of the cycles supported in the indicated half of the quantum grading. -/
def filteredRank {ι : Type} [Fintype ι] (qdeg : ι → ℤ) (rows : Matrix Bool ι ℚ)
    (Z : Submodule ℚ (ι → ℚ)) (dual : Bool) (k : ℤ) : ℕ :=
  let Low := {i : ι // (if dual then -qdeg i else qdeg i) < k}
  let lowProjection := LinearMap.funLeft ℚ ℚ (Subtype.val : Low → ι)
  Module.finrank ℚ ((Z ⊓ lowProjection.ker).map rows.mulVecLin)

/-- Rank of the two coherent orientation evaluations on filtered degree-zero cycles.
For dual cycles the same rows evaluate a functional on the tensors of 1 ± X.
An empty word has one circle per strand and zero differential. -/
def rank (d : Diagram) (dual : Bool) (k : ℤ) : ℕ :=
  if h : 0 < d.word.length then
    filteredRank (fun a : Basis d 0 => quantumDegree a.val) (orientationRows d h) (cycles d dual)
      dual k
  else
    let qdeg (l : Fin d.strands → Bool) : ℤ :=
      (d.strands : ℤ) - 2 * (Nat.card {i : Fin d.strands // l i = true} : ℤ)
    filteredRank qdeg (fun opposite l => character opposite l) ⊤ dual k

end

end Submission.Lib.LeeMovieRank
