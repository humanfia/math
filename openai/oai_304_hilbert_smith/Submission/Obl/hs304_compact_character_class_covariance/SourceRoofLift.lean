import Submission.Obl.hs304_compact_character_class_covariance.AdjointRoof
import Submission.Obl.hs304_compact_character_class_covariance.ClassBaseChange
import Submission.Obl.hs304_compact_character_class_covariance.FunctorRoofs
import Submission.Lib.HS304ProperSheaves.CanonicalOpenBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory Topology
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- An actual source roof over a transposed class lifts that class after
canonical open base change. Its domain and the map into the roof target
are arbitrary. -/
theorem derivedClass_lift_of_source_roof_on_openSquare (R : Type) [Ring R]
    {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (hu : IsOpenEmbedding u) (hv : IsOpenEmbedding v) (sq : IsPullback u f' f v)
    (P : DerivedSheaves (R := R) Y) {A B M : DerivedSheaves (R := R) X}
    (g : P ⟶ (derivedPushforward (R := R) f).obj A)
    (p : (derivedPullback (R := R) f).obj P ⟶ B) (a : B ⟶ A)
    (hgp : ((derivedPullbackPushforwardAdjunction (R := R) f).homEquiv _ _).symm g = p ≫ a)
    (s : M ⟶ B) (t : M ⟶ A)
    (hs : IsIso ((derivedPullback (R := R) u).map s))
    (ht : (derivedPullback (R := R) u).map t =
      (derivedPullback (R := R) u).map s ≫ (derivedPullback (R := R) u).map a) :
    ∃ w : (derivedPullback (R := R) v).obj P ⟶
        (derivedPullback (R := R) v).obj ((derivedPushforward (R := R) f).obj M),
      w ≫ (derivedPullback (R := R) v).map ((derivedPushforward (R := R) f).map t) =
        (derivedPullback (R := R) v).map g := by
  let U := derivedPullback (R := R) u
  let V := derivedPullback (R := R) v
  let e := canonicalOpenBaseChangeIso R f f' u v hu hv sq
  let g' := V.map g ≫ e.hom.app A
  let p' := (derivedPullbackSquareIso R f f' u v sq.w.symm).hom.app P ≫ U.map p
  have hg' : ((derivedPullbackPushforwardAdjunction (R := R) f').homEquiv _ _).symm g' =
      p' ≫ U.map a := by
    have h := derivedClassTranspose_baseChange R f f' u v sq.w.symm P A g
    change ((derivedPullbackPushforwardAdjunction (R := R) f').homEquiv _ _).symm g' = _ at h
    rw [hgp, U.map_comp, ← Category.assoc] at h
    exact h
  letI := hs
  obtain ⟨w, hw, _⟩ := targetClass_of_sourceRoof
    (derivedPullbackPushforwardAdjunction (R := R) f') g' p' (U.map a) hg'
    (U.map s) (U.map t) ht
  change w ≫ (U ⋙ derivedPushforward (R := R) f').map t = V.map g ≫ e.hom.app A at hw
  exact targetClass_lift_of_natIso e (V.map g) t w hw

end
end Submission.Obl.hs304_compact_character_class_covariance
