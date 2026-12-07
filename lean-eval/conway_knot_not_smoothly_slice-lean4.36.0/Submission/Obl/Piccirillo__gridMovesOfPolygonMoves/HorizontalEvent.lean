import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RulerLimits

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open LeanEval.KnotTheory

/-- An isolated horizontal edge in a stationary spatial configuration. The
two endpoint readings assign the ends of that edge to adjacent levels in
opposite orders. Every other vertex has its own unaffected level. -/
structure HorizontalEvent {V : Type*} (A B : SliceFrame V) where
  next : A.cycle.next = B.cycle.next
  pos : A.pos = B.pos
  normal : R3 →L[ℝ] ℝ
  hemisphere_left : 0 < normal depthAxis * A.normal depthAxis
  hemisphere_right : 0 < normal depthAxis * B.normal depthAxis
  plane : ℕ → ℝ
  monotone : Monotone plane
  at_left : ∀ v, plane (A.cycle.level v) = normal (A.pos v)
  at_right : ∀ v, plane (B.cycle.level v) = normal (B.pos v)
  edge : V
  lower : ℕ
  contact : plane lower = plane (lower+1)
  strict : ∀ i, i ≠ lower → plane i < plane (i+1)
  adjacent :
    (A.cycle.level edge = lower ∧ A.cycle.level (A.cycle.next edge) = lower+1) ∨
    (A.cycle.level edge = lower+1 ∧ A.cycle.level (A.cycle.next edge) = lower)
  swap_start : B.cycle.level edge = A.cycle.level (A.cycle.next edge)
  swap_end : B.cycle.level (A.cycle.next edge) = A.cycle.level edge
  fixed : ∀ v, v ≠ edge → v ≠ A.cycle.next edge → B.cycle.level v = A.cycle.level v
  distinct : Function.Injective A.cycle.level

def HorizontalInvariance : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (A B : SliceFrame V), HorizontalEvent A B → A.Compatible B

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
