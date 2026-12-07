-- Adapted from o166/x0611, commit af64bc6, Submission/Obl/hs304_concrete_character_measures/ClassBaseChange.lean.
import Submission.Lib.HS304ProperSheaves.DerivedBaseChangeMate

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Pulling back a target class and applying the actual base-change mate
transposes to the pullback of its source morphism. The domain is arbitrary,
so this also applies to local constant classes after further shrinking. -/
theorem derivedClassTranspose_baseChange (R : Type) [Ring R]
    {X Y X' Y' : TopCat.{0}}
    [HasDerivedCategory (CoeffSheaf R X)] [HasDerivedCategory (CoeffSheaf R Y)]
    [HasDerivedCategory (CoeffSheaf R X')] [HasDerivedCategory (CoeffSheaf R Y')]
    (f : X ⟶ Y) (f' : X' ⟶ Y') (u : X' ⟶ X) (v : Y' ⟶ Y)
    (h : f' ≫ v = u ≫ f)
    (P : DerivedSheaves (R := R) Y) (A : DerivedSheaves (R := R) X)
    (g : P ⟶ (derivedPushforward (R := R) f).obj A) :
    ((derivedPullbackPushforwardAdjunction (R := R) f').homEquiv _ _).symm
        ((derivedPullback (R := R) v).map g ≫
          (derivedBaseChange R f f' u v h).app A) =
      (derivedPullbackSquareIso R f f' u v h).hom.app P ≫
        (derivedPullback (R := R) u).map
          (((derivedPullbackPushforwardAdjunction (R := R) f).homEquiv _ _).symm g) := by
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [derivedBaseChange_counit]
  have hn := (derivedPullbackSquareIso R f f' u v h).hom.naturality g
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc]

end
end Submission.Obl.hs304_compact_character_class_covariance
