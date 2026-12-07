-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawComplex.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PatternMark
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Observations

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open Matrix ColorBundle
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteState Pattern.finiteInside
  ColorBundle.finiteGen ColorBundle.fiberFinite ColorBundle.Wiring.finiteLift
local infixr:75 " ≫ₘ " => ColorBundle.comp

/-- The full and fixed-color differentials representing the same raw cube. -/
structure RawComplex {B : Type} (P : Pattern B) where
  full : P.bundle.Hom P.bundle
  color : P.bundle.Hom P.bundle
  frame : Frame P.bundle
  basis : frame.std = P.characters
  differential : full ≫ₘ frame.std = frame.std ≫ₘ color

namespace RawComplex
variable {B C E : Type} {G : Wiring B C E} {P : Pattern B} {Q : Pattern C} (F : Charts G)
  (A : RawComplex P) (Z : RawComplex Q)

def marked (s : P.State) : Marked P.bundle (P.orientation s) := ⟨A.full,P.unitMap s⟩

def sew : RawComplex (Pattern.sew F P Q) where
  full := (Pattern.renumber F P Q).pull (F.assembly.tensor A.full (ident Q.bundle) +
    F.assembly.tensor (parity P.bundle) Z.full)
  color := (Pattern.renumber F P Q).pull (Frame.sewColor F A.color Z.color)
  frame := (Pattern.renumber F P Q).frame (Frame.sew F A.frame Z.frame)
  basis := by
    change (Pattern.renumber F P Q).pull (Join.map (F.colorGlue P.bundle Q.bundle) (F.glue P.bundle Q.bundle) A.frame.std Z.frame.std) = _
    rw [A.basis,Z.basis]
    exact Pattern.characters_sew F P Q
  differential := by
    let r := Pattern.renumber F P Q
    exact (r.pull_comp _ _).symm.trans <|
      (congrArg r.pull (Frame.assemble_differential F A.frame Z.frame A.full A.color Z.full Z.color
        A.differential Z.differential)).trans (r.pull_comp _ _)

private theorem marked_ext {X O : ColorBundle B} {M N : Marked X O}
    (hd : M.D = N.D) (hu : M.U = N.U) : M = N := by
  cases M
  cases N
  congr

theorem assembled (s : P.State) (t : Q.State) :
    (sew F A Z).marked (s,t) =
      (Pattern.renumber F P Q).marked (F.assembly.paste (A.marked s) (Z.marked t)
        (Pattern.output F P Q s t)) := by
  apply marked_ext
  · rfl
  · funext φ o a
    exact (Pattern.unit_sew F P Q s t o a).symm

/-- One can perform the independent reductions inside each raw disk before
gluing, retaining the fully grouped basis of all its resolutions as the source. -/
theorem reductions (s : P.State) (t : Q.State) {X : ColorBundle B} {Y : ColorBundle C}
    {M : Marked X (P.orientation s)} {N : Marked Y (Q.orientation t)}
    (hx : Reduces (A.marked s) M) (hy : Reduces (Z.marked t) N) :
    Reduces ((sew F A Z).marked (s,t)) (F.assembly.paste M N (Pattern.output F P Q s t)) := by
  rw [assembled]
  refine Reduces.trans (.single ((Pattern.renumber F P Q).edit_from_pull _)) ?_
  exact .trans (hx.onLeft F.assembly (Z.marked t) (Pattern.output F P Q s t))
    (hy.onRight F.assembly M (Pattern.output F P Q s t))

/-- With no interior circle there are no labels to transform at a crossing. -/
theorem characters_empty (no : ∀ s, IsEmpty (P.Inside s)) : P.characters = ident P.bundle := by
  funext φ z a
  rcases z with ⟨⟨p,y⟩,hy⟩
  rcases a with ⟨⟨q,x⟩,hx⟩
  by_cases h : p = q
  · subst q
    let _ := no p
    obtain rfl : x = y := Subsingleton.elim _ _
    rw [show P.characters φ ⟨⟨p,x⟩,hy⟩ ⟨⟨p,x⟩,hx⟩ = tensorCoeff x x from P.coefficient_same p x x]
    rw [show tensorCoeff x x = 1 by simp [tensorCoeff]]
    exact (Matrix.one_apply_eq (n := P.bundle.Fiber φ) (α := ℂ) ⟨⟨p,x⟩,hy⟩).symm
  · have hn : (⟨⟨p,y⟩,hy⟩ : P.bundle.Fiber φ) ≠ ⟨⟨q,x⟩,hx⟩ := by
      intro eq
      exact h (congrArg (fun t : P.bundle.Fiber φ => t.val.1) eq)
    rw [show P.characters φ ⟨⟨p,y⟩,hy⟩ ⟨⟨q,x⟩,hx⟩ = 0 from P.coefficient_diff h y x]
    exact (Matrix.one_apply_ne (n := P.bundle.Fiber φ) (α := ℂ) hn).symm

def elementary (D : P.bundle.Hom P.bundle) (no : ∀ s, IsEmpty (P.Inside s)) : RawComplex P where
  full := D
  color := D
  frame := Frame.trivial P.bundle
  basis := (characters_empty no).symm
  differential := by change _ ≫ₘ ident _ = ident _ ≫ₘ _; simp

end RawComplex
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
