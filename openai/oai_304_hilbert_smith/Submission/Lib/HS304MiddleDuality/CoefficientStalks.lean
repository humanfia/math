-- Adapted from: here:o174
-- From session x0631, commit 8bb6d89, CoefficientStalks.lean on the o174 branch.
import Submission.Lib.HS304MiddleDuality.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304MiddleDuality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance coefficientStalksDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coefficientStalksLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Constant presheaf stalk evaluation, natural in an arbitrary module. -/
def constantCoefficientPresheafStalkIso (X : TopCat.{0}) (x : X) :
    Functor.const (Opens X)ᵒᵖ ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x ≅
      𝟭 (ModuleCat.{0} ℝ) :=
  NatIso.ofComponents (fun V => by
    change colimit ((Functor.const (OpenNhds x)ᵒᵖ).obj V) ≅ V
    have hf : IsIso (colimit.desc ((Functor.const (OpenNhds x)ᵒᵖ).obj V)
        (constCocone (OpenNhds x)ᵒᵖ V)) :=
      ((colimit.isColimit _).nonempty_isColimit_iff_isIso_desc).mp
        ⟨isColimitConstCocone (OpenNhds x)ᵒᵖ V⟩
    exact @asIso (ModuleCat.{0} ℝ) _ _ _
      (colimit.desc ((Functor.const (OpenNhds x)ᵒᵖ).obj V)
        (constCocone (OpenNhds x)ᵒᵖ V)) hf) (by
    intro V W f
    change colimMap ((Functor.const (OpenNhds x)ᵒᵖ).map f) ≫
      colimit.desc _ (constCocone (OpenNhds x)ᵒᵖ W) =
      colimit.desc _ (constCocone (OpenNhds x)ᵒᵖ V) ≫ f
    apply colimit.hom_ext
    intro U
    rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
    simp)


/-- The actual constant sheaf has its coefficient module as stalk,
naturally in coefficients, without any connectedness assumption. -/
def constantCoefficientSheafStalkIso (X : TopCat.{0}) (x : X) :
    constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ) ⋙
      realStalkFunctor X x ≅ 𝟭 (ModuleCat.{0} ℝ) := by
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  let η := whiskerLeft (Functor.const (Opens X)ᵒᵖ)
    (whiskerRight (sheafificationAdjunction (Opens.grothendieckTopology X)
      (ModuleCat.{0} ℝ)).unit S)
  have hη (V : ModuleCat.{0} ℝ) : IsIso (η.app V) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} ℝ)
      ((Functor.const (Opens X)ᵒᵖ).obj V)
  letI (V : ModuleCat.{0} ℝ) : IsIso (η.app V) := hη V
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  exact (asIso η).symm ≪≫ constantCoefficientPresheafStalkIso X x

def plusSingleMiddleIso (X : TopCat.{0}) :
    DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0 ≅ 𝟭 (RealSheaf X) :=
  isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0)
      (DerivedCategory.homologyFunctor (RealSheaf X) 0) ≪≫
    DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf X) 0

/-- Constants placed in cochain degree zero have their original
coefficient module as actual middle stalk. -/
def constantCoefficientComplexStalkIso (X : TopCat.{0}) (x : X) :
    (constantComplexFunctor X ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0) ⋙
      realStalkFunctor X x ≅ 𝟭 (ModuleCat.{0} ℝ) :=
  isoWhiskerRight
      (isoWhiskerLeft (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ))
        (plusSingleMiddleIso X)) (realStalkFunctor X x) ≪≫
    constantCoefficientSheafStalkIso X x

def localMiddleStalkFunctor {X : TestSpace} (L : LocalCategoryData X) (x : X.top) :
    LocalCategory L ⥤ ModuleCat.{0} ℝ :=
  (localInclusion L ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) 0) ⋙
    realStalkFunctor X.top x

/-- The specified finite-constant functor is the ordinary coefficient
forgetful functor after taking actual local middle stalks. -/
def finiteConstantsMiddleStalkIso {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (x : (TestSpace.euclideanOpen (2 * j + 3) U).top) :
    M.finiteConstants U ⋙ localMiddleStalkFunctor (L (TestSpace.euclideanOpen (2 * j + 3) U)) x ≅
      forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ) :=
  isoWhiskerRight (M.finiteConstantsUnderlying U)
      (DerivedCategory.Plus.homologyFunctor (RealSheaf _) 0 ⋙ realStalkFunctor _ x) ≪≫
    isoWhiskerLeft (forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ))
      (constantCoefficientComplexStalkIso _ x)

end

end Submission.Lib.HS304MiddleDuality
