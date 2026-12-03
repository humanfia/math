-- Adapted from: here:o028
import Submission.Lib.HS304SheafWitt.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304SheafWitt

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance push_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intro F G a b; rfl

/-- The actual degree-zero cochain object before localization. -/
def singlePlusObject (X : TopCat.{0}) (A : RealSheaf X) : CochainComplex.Plus (RealSheaf X) :=
  ⟨(CochainComplex.singleFunctor (RealSheaf X) 0).obj A, ⟨0, inferInstance⟩⟩

/-- The canonical comparison with Mathlib's chosen single derived functor. -/
def singlePlusComparison (X : TopCat.{0}) (A : RealSheaf X) :
    DerivedCategory.Plus.Q.obj (singlePlusObject X A) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QCompιIso (RealSheaf X)).app (singlePlusObject X A) ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).app A).symm)

/-- Termwise direct image of a degree-zero cochain complex. -/
def mapSingleComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (A : RealSheaf X) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).mapCochainComplexPlus.obj (singlePlusObject X A) ≅
      singlePlusObject Y ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj A) :=
  (CochainComplex.Plus.ι (RealSheaf Y)).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (TopCat.Sheaf.pushforward (ModuleCat ℝ) f) (ComplexShape.up ℤ) 0).app A)

/-- The actual derived-functor unit on a degree-zero sheaf. This pins the
constant-coefficient comparison, including its scalar normalization. -/
def singlePushUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (A : RealSheaf X) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).obj
      ((TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj A) ⟶
    (derivedPush f).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A) :=
  (singlePlusComparison Y _).inv ≫
    DerivedCategory.Plus.Q.map (mapSingleComparison f A).inv ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).rightDerivedFunctorPlusUnit.app
        (singlePlusObject X A) ≫
      (derivedPush f).map (singlePlusComparison X A).hom

/-- The sheafification unit of the real constant presheaf. -/
def realConstantUnit (X : TopCat.{0}) :
    (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of ℝ ℝ) ⟶ (realConstant X).obj :=
  (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat ℝ)).unit.app _

/-- Canonical pullback of constant coefficients, sending the actual constant
section one to one. It is defined by the sheafification adjunction. -/
def constantPushMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    realConstant Y ⟶ (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).obj (realConstant X) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat ℝ)).homEquiv _ _).symm
    (Functor.whiskerLeft (Opens.map f).op (realConstantUnit X))

/-- The canonical constant-coefficient map in the actual derived category.
For a homeomorphism this is an isomorphism, with no free rescaling. -/
def canonicalConstantPush {X Y : TopCat.{0}} (f : X ⟶ Y) :
    realConstantComplex Y ⟶ (derivedPush f).obj (realConstantComplex X) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map (constantPushMap f) ≫
    singlePushUnit f (realConstant X)

end
end Submission.Lib.HS304SheafWitt
