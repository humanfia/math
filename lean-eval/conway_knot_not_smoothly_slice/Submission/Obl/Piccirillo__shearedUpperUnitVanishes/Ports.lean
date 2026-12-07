-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Ports.lean.
import Submission.Lib.LeeSaddles.Saddle

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Lib BraidLee LeeSaddles

variable {b : KnotBraid}

def nextNode (p : Node b) : Node b := (nextCrossing p.1,p.2)

private theorem through (s : Resolution b) (p : Node b) (h : ¬ atCrossing p.1 p.2) :
    joined s p (nextNode p) := ⟨p.1,Or.inl ⟨rfl,rfl,rfl,Or.inr h⟩⟩

/-- An arc runs between successive visits to a crossing along a braid strand.
The decreasing distance certifies that every node on it has the same circle
as the specified end of the arc. -/
structure WireReader (b : KnotBraid) (A : Type) where
  arc : Node b → A
  repr : A → Node b
  distance : Node b → ℕ
  section_arc : ∀ i, arc (repr i) = i
  at_zero : ∀ p, distance p = 0 → p = repr (arc p)
  step : ∀ p, distance p ≠ 0 → ¬ atCrossing p.1 p.2 ∧ distance (nextNode p) < distance p
  off : ∀ p, ¬ atCrossing p.1 p.2 → arc (nextNode p) = arc p

namespace WireReader
variable {A : Type} (F : WireReader b A)

theorem circle_repr (s : Resolution b) (p : Node b) :
    circleOf s (F.repr (F.arc p)) = circleOf s p := by
  by_cases h : F.distance p = 0
  · rw [← F.at_zero p h]
  obtain ⟨ho,hd⟩ := F.step p h
  rw [← F.off p ho]
  exact (circle_repr s (nextNode p)).trans (Quot.sound (through s p ho)).symm
termination_by F.distance p

def upper (j : Crossing b) (side : Bool) : Node b :=
  (j, if side then rightStrand j else leftStrand j)

def lower (j : Crossing b) (side : Bool) : Node b := nextNode (upper j side)

/-- Two local pairs at each crossing present all the resolution circles on the
arc alphabet. -/
def arcStep (s : Resolution b) (a z : A) : Prop :=
  ∃ j : Crossing b,
    (s j = decide (b.word[j] < 0) ∧ ∃ side, a = F.arc (upper j side) ∧ z = F.arc (lower j side)) ∨
    (s j ≠ decide (b.word[j] < 0) ∧
      ((a = F.arc (upper j false) ∧ z = F.arc (upper j true)) ∨
       (a = F.arc (lower j false) ∧ z = F.arc (lower j true))))

private theorem upper_lower (s : Resolution b) (j : Crossing b) (side : Bool)
    (h : s j = decide (b.word[j] < 0)) : joined s (upper j side) (lower j side) :=
  ⟨j,Or.inl ⟨rfl,rfl,rfl,Or.inl h⟩⟩

private theorem horizontal (s : Resolution b) (j : Crossing b)
    (h : s j ≠ decide (b.word[j] < 0)) :
    joined s (upper j false) (upper j true) ∧ joined s (lower j false) (lower j true) :=
  ⟨⟨j,Or.inr ⟨h,leftStrand_succ j,rfl,Or.inl ⟨rfl,rfl⟩⟩⟩,
    ⟨j,Or.inr ⟨h,leftStrand_succ j,rfl,Or.inr ⟨rfl,rfl⟩⟩⟩⟩

private theorem respect_arcs (s : Resolution b) (a z : A) (h : F.arcStep s a z) :
    circleOf s (F.repr a) = circleOf s (F.repr z) := by
  rcases h with ⟨j,⟨hv,side,rfl,rfl⟩ | ⟨hv,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩⟩
  · rw [F.circle_repr,F.circle_repr]
    exact Quot.sound (upper_lower s j side hv)
  · rw [F.circle_repr,F.circle_repr]
    exact Quot.sound (horizontal s j hv).1
  · rw [F.circle_repr,F.circle_repr]
    exact Quot.sound (horizontal s j hv).2

private theorem respect_nodes (s : Resolution b) (p q : Node b) (h : joined s p q) :
    Quot.mk (F.arcStep s) (F.arc p) = Quot.mk _ (F.arc q) := by
  obtain ⟨j,h⟩ := h
  rcases p with ⟨k,i⟩
  rcases q with ⟨l,t⟩
  rcases h with ⟨hk,hl,hit,hv⟩ | ⟨hv,hi,ht,hl⟩
  · change k = j at hk
    change l.val = (nextCrossing j).val at hl
    change i = t at hit
    have hl' := Fin.ext hl
    subst k l t
    by_cases ha : atCrossing j i
    · have hh := hv.resolve_right (not_not_intro ha)
      rcases (atCrossing_iff j i).mp ha with rfl | rfl
      · exact Quot.sound ⟨j,Or.inl ⟨hh,false,rfl,rfl⟩⟩
      · exact Quot.sound ⟨j,Or.inl ⟨hh,true,rfl,rfl⟩⟩
    · exact congrArg (Quot.mk _) (F.off (j,i) ha).symm
  · change i.val + 1 = b.word[j].natAbs at hi
    change t.val = (rightStrand j).val at ht
    have hi' : i = leftStrand j := Fin.ext (by have := leftStrand_succ j; omega)
    have ht' := Fin.ext ht
    subst i t
    rcases hl with ⟨hk,hl⟩ | ⟨hk,hl⟩
    · change k = j at hk
      change l = j at hl
      subst k l
      exact Quot.sound ⟨j,Or.inr ⟨hv,Or.inl ⟨rfl,rfl⟩⟩⟩
    · change k.val = (nextCrossing j).val at hk
      change l.val = (nextCrossing j).val at hl
      have hk' := Fin.ext hk
      have hl' := Fin.ext hl
      subst k l
      exact Quot.sound ⟨j,Or.inr ⟨hv,Or.inr ⟨rfl,rfl⟩⟩⟩

/-- This equivalence works simultaneously for every resolution of the diagram. -/
def circles (s : Resolution b) : Circle s ≃ Quot (F.arcStep s) where
  toFun := Quot.lift (fun p => Quot.mk _ (F.arc p)) (F.respect_nodes s)
  invFun := Quot.lift (fun a => circleOf s (F.repr a)) (F.respect_arcs s)
  left_inv := by rintro ⟨p⟩; exact F.circle_repr s p
  right_inv := by rintro ⟨i⟩; exact congrArg (Quot.mk _) (F.section_arc i)

@[simp] theorem circles_node (s : Resolution b) (p : Node b) :
    F.circles s (circleOf s p) = Quot.mk (F.arcStep s) (F.arc p) := rfl

end WireReader
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
