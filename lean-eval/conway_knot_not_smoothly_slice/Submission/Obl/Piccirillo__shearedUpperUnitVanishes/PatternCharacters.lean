-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/PatternCharacters.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionPattern
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PullCoordinates
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.MixedCoefficients

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Pattern

open Matrix ColorBundle
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical
noncomputable section
attribute [local instance] finiteState finiteInside finiteGen fiberFinite Wiring.finiteLift

variable {B C E : Type} {G : Wiring B C E} (F : Charts G) (P : Pattern B) (Q : Pattern C)

abbrev leftLabel {p : P.State × Q.State} (x : (sew F P Q).Inside p → Bool) : P.Inside p.1 → Bool :=
  fun i => x (.inl (.inl i))

abbrev rightLabel {p : P.State × Q.State} (x : (sew F P Q).Inside p → Bool) : Q.Inside p.2 → Bool :=
  fun i => x (.inl (.inr i))

abbrev freeLabel {p : P.State × Q.State} (x : (sew F P Q).Inside p → Bool) : Seam F P Q p.1 p.2 → Bool :=
  fun i => x (.inr i)

private def groupPair {p : P.State × Q.State} (x : (sew F P Q).Inside p → Bool)
    {φ : E → Bool} (h : Fits (F (P.mate p.1) (Q.mate p.2)).mate φ) :
    Charts.Pair F P.bundle Q.bundle φ :=
  ⟨(⟨p.1,leftLabel F P Q x⟩,⟨p.2,rightLabel F P Q x⟩),h⟩

/-- The recursive Fourier transform is the usual block of Lee character
tensors on the complete set of internal circles, in every exterior color. -/
theorem characters_sew :
    (renumber F P Q).pull
      (Join.map (F.colorGlue P.bundle Q.bundle) (F.glue P.bundle Q.bundle)
        P.characters Q.characters) = (sew F P Q).characters := by
  funext φ z a
  rcases z with ⟨⟨p,y⟩,hy⟩
  rcases a with ⟨⟨q,x⟩,hx⟩
  have hp (u : B → Bool) (z a : P.bundle.Fiber u) :
      P.characters u z a = P.coefficient z.val a.val := rfl
  have hq (u : C → Bool) (z a : Q.bundle.Fiber u) :
      Q.characters u z a = Q.coefficient z.val a.val := rfl
  let zy := groupPair F P Q y hy
  let ax := groupPair F P Q x hx
  change Join.map (F.colorGlue P.bundle Q.bundle) (F.glue P.bundle Q.bundle)
    P.characters Q.characters φ
      ((F.groupJoined P.bundle Q.bundle φ).symm ⟨zy,freeLabel F P Q y⟩)
      ((F.groupJoined P.bundle Q.bundle φ).symm ⟨ax,freeLabel F P Q x⟩) =
    (sew F P Q).coefficient ⟨p,y⟩ ⟨q,x⟩
  by_cases e : p = q
  · subst q
    refine (F.mixed_same_mate hp hq zy ax rfl rfl _ _).trans ?_
    exact (coefficient_sew F P Q p x y).symm
  · have h : P.coefficient zy.val.1 ax.val.1 * Q.coefficient zy.val.2 ax.val.2 = 0 := by
      by_cases h₁ : p.1 = q.1
      · have h₂ : p.2 ≠ q.2 := fun e' => e (Prod.ext h₁ e')
        exact mul_eq_zero_of_right _ (Q.coefficient_diff h₂ _ _)
      · exact mul_eq_zero_of_left (P.coefficient_diff h₁ _ _) _
    exact (F.mixed_zero hp hq zy ax h _ _).trans ((sew F P Q).coefficient_diff e y x).symm

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Pattern
