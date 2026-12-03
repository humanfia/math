-- Adapted from o166/x0611, commit124b62f, Submission/Obl/hs304_concrete_character_measures/DerivedClassPullback.lean; specialized to the actual real constant line.
import Submission.Obl.hs304_compact_character_class_covariance.ConstantPullback

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {X Y : TopCat.{0}}
  [HasDerivedCategory.{1} (RealSheaf X)] [HasDerivedCategory.{1} (RealSheaf Y)]

/-- Transpose a target class to the actual source constant single. -/
def constantDerivedClassEquiv (f : X ⟶ Y) (n : ℤ)
    (A : DerivedSheaves (R := ℝ) X) :
    (((DerivedCategory.Plus.singleFunctor (RealSheaf Y) n).obj
      (realConstant Y)) ⟶ (derivedPushforward (R := ℝ) f).obj A) ≃
      (((DerivedCategory.Plus.singleFunctor (RealSheaf X) n).obj
        (realConstant X)) ⟶ A) :=
  ((derivedPullbackPushforwardAdjunction (R := ℝ) f).homEquiv _ A).symm.trans
    (Iso.homCongr (derivedConstantPullbackIso f n) (Iso.refl A))

/-- The transpose is taken with the specified constant pullback iso. -/
theorem constantDerivedClassEquiv_apply (f : X ⟶ Y) (n : ℤ)
    (A : DerivedSheaves (R := ℝ) X)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y) n).obj
      (realConstant Y) ⟶ (derivedPushforward (R := ℝ) f).obj A) :
    constantDerivedClassEquiv f n A g =
      (derivedConstantPullbackIso f n).inv ≫
        ((derivedPullbackPushforwardAdjunction (R := ℝ) f).homEquiv _ A).symm g := by
  simp only [constantDerivedClassEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id]

/-- The literal adjunction unit recovers a class from its source transpose. -/
theorem constantDerivedClassEquiv_recover (f : X ⟶ Y) (n : ℤ)
    (A : DerivedSheaves (R := ℝ) X)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y) n).obj
      (realConstant Y) ⟶ (derivedPushforward (R := ℝ) f).obj A) :
    (derivedPullbackPushforwardAdjunction (R := ℝ) f).unit.app _ ≫
        (derivedPushforward (R := ℝ) f).map
          ((derivedConstantPullbackIso f n).hom ≫
            constantDerivedClassEquiv f n A g) = g := by
  have h := (constantDerivedClassEquiv f n A).symm_apply_apply g
  simpa only [constantDerivedClassEquiv, Equiv.symm_trans_apply, Iso.homCongr_symm,
    Iso.homCongr_apply, Iso.symm_inv, Iso.refl_symm, Iso.refl_hom, Equiv.symm_symm,
    Category.comp_id, Adjunction.homEquiv_unit] using h

/-- The transpose respects every actual source derived morphism. -/
theorem constantDerivedClassEquiv_naturality (f : X ⟶ Y) (n : ℤ)
    {A B : DerivedSheaves (R := ℝ) X} (t : A ⟶ B)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y) n).obj
      (realConstant Y) ⟶ (derivedPushforward (R := ℝ) f).obj A) :
    constantDerivedClassEquiv f n B
        (g ≫ (derivedPushforward (R := ℝ) f).map t) =
      constantDerivedClassEquiv f n A g ≫ t := by
  simp only [constantDerivedClassEquiv_apply,
    Adjunction.homEquiv_naturality_right_symm, Category.assoc]

end
end Submission.Obl.hs304_compact_character_class_covariance
