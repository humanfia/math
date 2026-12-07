import ChallengeDeps
import Mathlib

namespace Submission.Lib.BraidLee

open LeanEval.KnotTheory

/-- Position at the bottom of the braid, using the challenge's one-based strand positions. -/
def endPos (word : List ℤ) (start : ℕ) : ℕ :=
  word.foldl (fun p g =>
    if p = g.natAbs then g.natAbs + 1 else if p = g.natAbs + 1 then g.natAbs else p) start

/-- A valid braid with one orbit of strands. The vertex bound packages
the very same closure polyline that is used in the challenge. -/
structure KnotBraid where
  strands : ℕ
  word : List ℤ
  nonempty : word ≠ []
  valid : ∀ g ∈ word, 0 < g.natAbs ∧ g.natAbs < strands
  oneComponent : ∀ p : ℕ, 1 ≤ p → p ≤ strands → ∃ k : ℕ, (endPos word)^[k] 1 = p
  three_le : 3 ≤ (braidClosure strands word).length

noncomputable def KnotBraid.toPL (b : KnotBraid) : PLKnot :=
  ⟨braidClosure b.strands b.word, b.three_le⟩

abbrev Crossing (b : KnotBraid) := Fin b.word.length
abbrev Node (b : KnotBraid) := Crossing b × Fin b.strands
abbrev Resolution (b : KnotBraid) := Crossing b → Bool

def nextLevel {b : KnotBraid} (j : Crossing b) : ℕ := (j.val + 1) % b.word.length

/-- The two strand positions participating in this crossing. -/
def atCrossing {b : KnotBraid} (j : Crossing b) (k : Fin b.strands) : Prop :=
  k.val + 1 = b.word[j].natAbs ∨ k.val = b.word[j].natAbs

/-- Edges of a complete resolution. Levels are cyclically ordered. The
oriented smoothing is vertical; the other joins the two affected positions
horizontally at both levels. Taking the equivalence closure forgets the
direction used to list these undirected edges. -/
def joined {b : KnotBraid} (s : Resolution b) (p q : Node b) : Prop :=
  ∃ j : Crossing b,
    let vertical := s j = decide (b.word[j] < 0)
    (p.1 = j ∧ q.1.val = nextLevel j ∧ p.2 = q.2 ∧ (vertical ∨ ¬ atCrossing j p.2)) ∨
    (¬ vertical ∧ p.2.val + 1 = b.word[j].natAbs ∧ q.2.val = b.word[j].natAbs ∧
      ((p.1 = j ∧ q.1 = j) ∨ (p.1.val = nextLevel j ∧ q.1.val = nextLevel j)))

abbrev Circle {b : KnotBraid} (s : Resolution b) := Quot (joined s)

/-- False labels a circle by 1; true labels it by X in the Lee algebra. -/
abbrev Enhancement (b : KnotBraid) := (s : Resolution b) × (Circle s → Bool)

def circleOf {b : KnotBraid} (s : Resolution b) (p : Node b) : Circle s := Quot.mk _ p

noncomputable def ones {b : KnotBraid} (s : Resolution b) : ℕ :=
  Nat.card {j : Crossing b // s j = true}

noncomputable def xCount {b : KnotBraid} (a : Enhancement b) : ℕ :=
  Nat.card {c : Circle a.1 // a.2 c = true}

noncomputable def homDegree {b : KnotBraid} (a : Enhancement b) : ℤ :=
  (ones a.1 : ℤ) - b.word.countP (· < 0)

noncomputable def quantumDegree {b : KnotBraid} (a : Enhancement b) : ℤ :=
  (Nat.card (Circle a.1) : ℤ) - 2 * (xCount a : ℤ) + (ones a.1 : ℤ) +
    (b.word.countP (· > 0) : ℤ) - 2 * (b.word.countP (· < 0) : ℤ)

def incident {b : KnotBraid} (j : Crossing b) (p : Node b) : Prop :=
  (p.1 = j ∨ p.1.val = nextLevel j) ∧ atCrossing j p.2

/-- Unaffected circles retain their labels. For a merge, the parity of
the total number of X labels is preserved by multiplication with X²=1.
For a split it changes, by the two summands of the Lee comultiplication. -/
def saddleLabels {b : KnotBraid} (j : Crossing b) (a z : Enhancement b) : Prop :=
  (∀ p : Node b, (∀ q : Node b, incident j q → circleOf a.1 p ≠ circleOf a.1 q) →
    a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p)) ∧
  ((Nat.card (Circle a.1) = Nat.card (Circle z.1) + 1 ∧ xCount a % 2 = xCount z % 2) ∨
    (Nat.card (Circle z.1) = Nat.card (Circle a.1) + 1 ∧ xCount a % 2 ≠ xCount z % 2))

def cubeEdge {b : KnotBraid} (j : Crossing b) (s t : Resolution b) : Prop :=
  s j = false ∧ t j = true ∧ ∀ k ≠ j, s k = t k

/-- Signed edge coefficient in the normalized rational Lee complex. -/
noncomputable def coefficient {b : KnotBraid} (a z : Enhancement b) : ℚ := by
  classical
  exact ∑ j : Crossing b,
    if cubeEdge j a.1 z.1 ∧ saddleLabels j a z then
      (-1 : ℚ) ^ Nat.card {k : Crossing b // k < j ∧ a.1 k = true}
    else 0

abbrev Basis (b : KnotBraid) (i : ℤ) := {a : Enhancement b // homDegree a = i}

noncomputable def differential (b : KnotBraid) (i : ℤ) :
    Matrix (Basis b (i + 1)) (Basis b i) ℚ :=
  fun z a => coefficient a.val z.val

/-- The dimension of the filtration ≥1 image in homological degree zero.
Subtract the rank of the outgoing differential on the high coordinates,
then subtract the dimension of the boundaries supported there. -/
noncomputable def rankAtOne (b : KnotBraid) : ℤ := by
  classical
  let High := {a : Basis b 0 // 1 ≤ quantumDegree a.val}
  let Low := {a : Basis b 0 // quantumDegree a.val < 1}
  let incoming : Matrix (Basis b 0) (Basis b (-1)) ℚ := by
    simpa only [neg_add_cancel] using differential b (-1)
  let outgoing := differential b 0
  letI : Fintype High := Fintype.ofFinite _
  letI : Fintype (Basis b (-1)) := Fintype.ofFinite _
  let highColumns := outgoing.submatrix id (Subtype.val : High → Basis b 0)
  let lowRows := incoming.submatrix (Subtype.val : Low → Basis b 0) id
  exact (Nat.card High : ℤ) - (highColumns.rank : ℤ) - (incoming.rank : ℤ) + (lowRows.rank : ℤ)

end Submission.Lib.BraidLee
