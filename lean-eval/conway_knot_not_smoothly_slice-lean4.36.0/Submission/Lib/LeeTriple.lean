import Submission.Lib.LeeMovieRank

/-! Enhanced states, the two matched pairs and the five retained resolutions
for the positive three-letter braid relation at the front of a word. -/

namespace Submission.Lib.LeeTriple

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

noncomputable section

/-- The letters at positions zero and two are both the outer generator. -/
structure Front where
  strands : ℕ
  exterior : List ℤ
  outer : Fin strands
  inner : Fin strands

namespace Front

def diagram (b : Front) : Diagram :=
  ⟨b.strands, (b.outer.val : ℤ) :: (b.inner.val : ℤ) :: (b.outer.val : ℤ) :: b.exterior⟩

def swap (b : Front) : Front := { b with outer := b.inner, inner := b.outer }

def Valid (b : Front) : Prop :=
  (Diagram.mk b.strands b.exterior).Valid ∧ 0 < b.outer.val ∧ 0 < b.inner.val ∧
    (b.outer.val + 1 = b.inner.val ∨ b.inner.val + 1 = b.outer.val)

def pos (b : Front) (j : Fin 3) : Crossing b.diagram :=
  ⟨j.val, by have := j.isLt; simp [diagram]; omega⟩

def bits (b : Front) (a : Enhancement b.diagram) : Bool × Bool × Bool :=
  (a.1 (b.pos 0), a.1 (b.pos 1), a.1 (b.pos 2))

inductive Part where
  | keep | source | target
  deriving DecidableEq

/-- In 101 the nodes at level one on the two outer strands lie on the free circle. -/
def part (b : Front) (a : Enhancement b.diagram) : Part :=
  match b.bits a with
  | (false, false, true) => .source
  | (true, false, true) =>
    if a.2 (circleOf a.1 (b.pos 1, b.outer)) then .target else .source
  | (true, true, true) => .target
  | _ => .keep

abbrev Kept (b : Front) := {a : Enhancement b.diagram // b.part a = .keep}
abbrev Source (b : Front) := {a : Enhancement b.diagram // b.part a = .source}
abbrev Target (b : Front) := {a : Enhancement b.diagram // b.part a = .target}

def weight (b : Front) (u : b.Source) : ℚ := if u.val.1 (b.pos 0) then -1 else 1

/-- The levels outside the two internal slices include the cut at zero, also
when the word ends just after the third crossing. -/
def sameExterior (b : Front) (a u : Enhancement b.diagram) : Prop :=
  (∀ j : Crossing b.diagram, 3 ≤ j.val → a.1 j = u.1 j) ∧
  ∀ p : Node b.diagram, p.1.val = 0 ∨ 3 ≤ p.1.val →
    a.2 (circleOf a.1 p) = u.2 (circleOf u.1 p)

/-- Copy the first occurrence of the singleton outer smoothing to its last
occurrence by matching the labeling on both boundaries and the exterior. -/
def duplicate (b : Front) (u : b.Source) (a : b.Kept) : ℚ :=
  if b.bits u.val = (false, false, true) ∧ b.bits a.val = (true, false, false) ∧
     b.sameExterior a.val u.val then 1 else 0

local instance sourceFintype (b : Front) : Fintype b.Source := Fintype.ofFinite _

/-- Differential on retained enhancements with both singleton occurrences
contributing to the column for the repeated letter. -/
def folded (b : Front) : Matrix b.Kept b.Kept ℚ :=
  fun z a => coefficient a.val z.val +
    ∑ u : b.Source, coefficient u.val z.val * b.duplicate u a

/-- The signed unit blocks and the other incoming column at the split-off X circle. -/
structure Pivots (b : Front) where
  mate : b.Source ≃ b.Target
  entry : ∀ z a : b.Source, coefficient a.val (mate z).val =
    if z = a then b.weight a else 0
  quantum : ∀ a : b.Source, quantumDegree (mate a).val = quantumDegree a.val
  incoming : ∀ (u : b.Source) (a : b.Kept), b.bits u.val = (false, false, true) →
    coefficient a.val (mate u).val = -b.duplicate u a

/-- The enhanced-state identification between the surviving tangles, including
its effect at the cut on the vertical resolution. -/
structure RetainedEquiv (b : Front) where
  enh : b.Kept ≃ b.swap.Kept
  hom : ∀ a, homDegree (enh a).val = homDegree a.val
  quantum : ∀ a, quantumDegree (enh a).val = quantumDegree a.val
  coeff : ∀ z a, b.swap.folded (enh z) (enh a) = b.folded z a
  oriented_iff : ∀ a, (enh a).val.1 = oriented b.swap.diagram ↔ a.val.1 = oriented b.diagram
  cut : ∀ (a : b.Kept), a.val.1 = oriented b.diagram → ∀ k : Fin b.strands,
    (enh a).val.2 (circleOf (enh a).val.1 (b.swap.pos 0, k)) =
      a.val.2 (circleOf a.val.1 (b.pos 0, k))

end Front

end

end Submission.Lib.LeeTriple
