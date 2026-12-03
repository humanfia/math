-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! Exact inverse image and its actual bounded-below derived functor. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Limits

variable {R : Type} [Ring R] {X Y : TopCat.{0}}

noncomputable scoped instance pullback_additive (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) f).Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasDerivedCategory.{1} (CoeffSheaf R X)] [HasDerivedCategory.{1} (CoeffSheaf R Y)]

/-- Inverse image is exact; its canonical derived functor is therefore
computed degreewise, with an invertible derived unit. -/
noncomputable def derivedPullback (f : X ⟶ Y) : DerivedSheaves (R := R) Y ⥤
    DerivedSheaves (R := R) X :=
  (TopCat.Sheaf.pullback (ModuleCat.{0} R) f).rightDerivedFunctorPlus

noncomputable scoped instance derivedPullback_commShift (f : X ⟶ Y) :
    (derivedPullback (R := R) f).CommShift ℤ := by
  dsimp [derivedPullback]
  infer_instance

scoped instance derivedPullback_triangulated (f : X ⟶ Y) :
    (derivedPullback (R := R) f).IsTriangulated := by
  dsimp [derivedPullback]
  infer_instance

scoped instance derivedPullback_additive (f : X ⟶ Y) :
    (derivedPullback (R := R) f).Additive := by
  dsimp [derivedPullback]
  infer_instance

/-- The inverse image of any bounded-below complex needs no resolution. -/
noncomputable def derivedPullbackFactors (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} R) f).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ derivedPullback (R := R) f :=
  exactDerivedFactors _

/-- Inverse image preserves a sheaf placed in any single degree. -/
noncomputable def derivedPullbackSingleIso (f : X ⟶ Y) (n : ℤ) (A : CoeffSheaf R Y) :
    (derivedPullback (R := R) f).obj ((DerivedCategory.Plus.singleFunctor _ n).obj A) ≅
      (DerivedCategory.Plus.singleFunctor _ n).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{0} R) f).obj A) :=
  exactDerivedSingleIso _ n A

/-- The actual derived inverse-image/direct-image adjunction. -/
noncomputable def derivedPullbackPushforwardAdjunction (f : X ⟶ Y) :
    derivedPullback (R := R) f ⊣ derivedPushforward (R := R) f :=
  exactDerivedAdjunction (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f)

scoped instance derivedPullback_isLeftAdjoint (f : X ⟶ Y) :
    (derivedPullback (R := R) f).IsLeftAdjoint :=
  (derivedPullbackPushforwardAdjunction (R := R) f).isLeftAdjoint

scoped instance derivedPushforward_isRightAdjoint (f : X ⟶ Y) :
    (derivedPushforward (R := R) f).IsRightAdjoint :=
  (derivedPullbackPushforwardAdjunction (R := R) f).isRightAdjoint

end Submission.Lib.HS304DerivedSheaves
