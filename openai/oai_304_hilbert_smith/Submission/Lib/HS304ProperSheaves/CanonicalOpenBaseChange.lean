-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.CanonicalBaseChangeIsIso
import Submission.Lib.HS304ProperSheaves.SheafBaseChangeShift
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange

/-! Invertibility of the actual canonical derived open-base-change mate. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable (R : Type) [Ring R] {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v)
    (sq : IsPullback u f' f v)

include hu hv sq

/-- The accepted canonical derived base-change mate is invertible for
every Cartesian square of open embeddings and every coefficient ring. -/
theorem openSquare_canonicalDerivedBaseChange_isIso :
    IsIso (derivedBaseChange R f f' u v sq.w.symm) :=
  derivedBaseChange_isIso_of_natIso R f f' u v sq.w.symm
    hu.isEmbedding.isInducing hv.isEmbedding.isInducing
    (Submission.Lib.HS304TestTopology.derivedOpenSquarePullbackIso R f f' u v hu hv sq)

/-- Open base change packaged using the specific canonical mate. -/
def canonicalOpenBaseChangeIso :
    derivedPushforward (R := R) f ⋙ derivedPullback (R := R) v ≅
      derivedPullback (R := R) u ⋙ derivedPushforward (R := R) f' := by
  have := openSquare_canonicalDerivedBaseChange_isIso R f f' u v hu hv sq
  exact asIso (derivedBaseChange R f f' u v sq.w.symm)

/-- This canonical open-base-change isomorphism respects the chosen shifts. -/
theorem canonicalOpenBaseChangeIso_commShift :
    NatTrans.CommShift (canonicalOpenBaseChangeIso R f f' u v hu hv sq).hom ℤ := by
  change NatTrans.CommShift (derivedBaseChange R f f' u v sq.w.symm) ℤ
  exact derivedBaseChange_commShift R f f' u v sq.w.symm

end

end Submission.Lib.HS304ProperSheaves
