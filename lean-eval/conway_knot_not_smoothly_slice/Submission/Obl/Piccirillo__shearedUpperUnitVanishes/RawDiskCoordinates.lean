-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawDiskCoordinates.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskChart Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

variable {s : Resolution braid} {r : Bool} {w v : ℕ}

def terminalMate (C : Chart s r 31 w) (k : Fin 12) : Fin 12 :=
  (endPosition r).symm (C.matching.mate (endPosition r k))

theorem endOf_choice (C : Chart s r 31 w) (k : Fin 12) :
    endOf C (seamOwner C k) = k ∨ endOf C (seamOwner C k) = terminalMate C k := by
  by_cases h : endPosition r k < C.matching.mate (endPosition r k)
  · left
    simp [endOf,seamOwner,IsMatching.owner,h]
  · right
    simp [endOf,seamOwner,IsMatching.owner,h,terminalMate]

theorem owner_terminalMate (C : Chart s r 31 w) (k : Fin 12) :
    seamOwner C (terminalMate C k) = seamOwner C k := by
  simp [seamOwner,terminalMate,C.matching.owner_mate]

theorem terminalMate_val (C : Chart s r 31 w) (k : Fin 12) :
    (terminalMate C k).val = digit w k.val := rfl

theorem constant_on_owner {E : Type*} (C : Chart s r 31 w) (f : Fin 12 → E)
    (hf : ∀ k, f (terminalMate C k) = f k) {j k : Fin 12}
    (h : seamOwner C j = seamOwner C k) : f j = f k := by
  have choice (k : Fin 12) : f (endOf C (seamOwner C k)) = f k := by
    rcases endOf_choice C k with eq | eq
    · exact congrArg f eq
    · exact (congrArg f eq).trans (hf k)
  exact (choice j).symm.trans ((congrArg (f ∘ endOf C) h).trans (choice k))

theorem seamCircle_repr (s : Resolution braid) (k : Fin 12) :
    seamCircle s k = circleOf s (braidWires.repr (seam k)) := rfl

theorem seamCircle_node (s : Resolution braid) (k : Fin 12) (p : Node braid)
    (h : braidWires.arc p = seam k) : seamCircle s k = circleOf s p := by
  rw [seamCircle_repr,← h]
  exact braidWires.circle_repr s p

variable (L : Chart s false 31 w) (R : Chart s true 31 v)

theorem close_left (a : Arc false 31) :
    closeCircles s (circleOf s (braidWires.repr a.val)) =
      leftComponent (leftSeam s) (rightSeam s) (Quot.mk _ a) :=
  (closeCircles s).eq_symm_apply.mp rfl

theorem close_right (a : Arc true 31) :
    closeCircles s (circleOf s (braidWires.repr a.val)) =
      rightComponent (leftSeam s) (rightSeam s) (Quot.mk _ a) :=
  (closeCircles s).eq_symm_apply.mp rfl

def leftRead (x : Fin L.closed ⊕ OpenArc L.matching) : Blocks L R :=
  Sum.elim Sum.inl (fun a => .inr (.inr (Quot.mk _ (endOf L a)))) x

def rightRead (x : Fin R.closed ⊕ OpenArc R.matching) : Blocks L R :=
  Sum.elim (fun j => .inr (.inl j)) (fun a => .inr (.inr (Quot.mk _ (endOf R a)))) x

theorem layout_left (a : Arc false 31) :
    layout L R (circleOf s (braidWires.repr a.val)) = leftRead L R (L.parts (Quot.mk _ a)) := by
  change assemble L R (closeCircles s _) = _
  rw [close_left]
  change Sum.map id _ (splitUnused L.parts (seamOwner L) (seam_left L) _) = _
  rw [ResolutionGluing.split_left]
  cases e : L.parts (Quot.mk _ a) <;> erw [e] <;> rfl

theorem layout_right (a : Arc true 31) :
    layout L R (circleOf s (braidWires.repr a.val)) = rightRead L R (R.parts (Quot.mk _ a)) := by
  change assemble L R (closeCircles s _) = _
  rw [close_right]
  change Sum.inr (Sum.map id _ (splitRight (seamOwner L) (rightSeam s) R.parts (seamOwner R) (seam_right R)
    (rightComponent (seamOwner L) (rightSeam s) (Quot.mk _ a)))) = _
  rw [splitRight_right]
  cases e : R.parts (Quot.mk _ a) <;> erw [e] <;> rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing
