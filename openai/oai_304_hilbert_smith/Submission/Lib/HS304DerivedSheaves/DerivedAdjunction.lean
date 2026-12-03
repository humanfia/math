-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! The adjunction of an exact left adjoint and the actual bounded-below right derived functor. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- An additive adjunction acts degreewise on bounded-below complexes. -/
noncomputable def cochainPlusAdjunction (adj : F ⊣ G) :
    F.mapCochainComplexPlus ⊣ G.mapCochainComplexPlus where
  unit := adj.unit.mapCochainComplexPlus
  counit := adj.counit.mapCochainComplexPlus
  left_triangle_components := by
    intro K
    apply (CochainComplex.Plus.ι D).map_injective
    ext n
    exact adj.left_triangle_components (K.obj.X n)
  right_triangle_components := by
    intro K
    apply (CochainComplex.Plus.ι C).map_injective
    ext n
    exact adj.right_triangle_components (K.obj.X n)

/-- Localization at homotopy equivalences transports the degreewise adjunction. -/
noncomputable def homotopyPlusAdjunction (adj : F ⊣ G) :
    F.mapHomotopyCategoryPlus ⊣ G.mapHomotopyCategoryPlus := by
  letI : CatCommSq F.mapCochainComplexPlus (HomotopyCategory.Plus.quotient C)
      (HomotopyCategory.Plus.quotient D) F.mapHomotopyCategoryPlus :=
    ⟨F.quotientCompMapHomotopyCategoryPlusIso.symm⟩
  letI : CatCommSq G.mapCochainComplexPlus (HomotopyCategory.Plus.quotient D)
      (HomotopyCategory.Plus.quotient C) G.mapHomotopyCategoryPlus :=
    ⟨G.quotientCompMapHomotopyCategoryPlusIso.symm⟩
  exact (cochainPlusAdjunction adj).localization
    (HomotopyCategory.Plus.quotient C)
    ((homotopyEquivalences C (ComplexShape.up ℤ)).inverseImage (CochainComplex.Plus.ι C))
    (HomotopyCategory.Plus.quotient D)
    ((homotopyEquivalences D (ComplexShape.up ℤ)).inverseImage (CochainComplex.Plus.ι D))
    F.mapHomotopyCategoryPlus G.mapHomotopyCategoryPlus

variable [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The exact left adjoint descends along quasi-isomorphisms and is also
its own left derived functor. -/
noncomputable scoped instance exactDerived_isLeftDerived :
    F.rightDerivedFunctorPlus.IsLeftDerivedFunctor (inv F.rightDerivedFunctorPlusUnith)
      (HomotopyCategory.Plus.quasiIso C) :=
  Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso F.rightDerivedFunctorPlusUnith).symm

/-- An exact left adjoint is left adjoint to the canonical bounded-below
derived functor of its right adjoint. -/
noncomputable def exactDerivedAdjunction (adj : F ⊣ G) :
    F.rightDerivedFunctorPlus ⊣ G.rightDerivedFunctorPlus := by
  let α := inv F.rightDerivedFunctorPlusUnith
  let β := G.rightDerivedFunctorPlusUnith
  let α' := (Functor.associator _ _ _).inv ≫ whiskerRight α G.rightDerivedFunctorPlus
  let β' := whiskerRight β F.rightDerivedFunctorPlus ≫ (Functor.associator _ _ _).hom
  have : IsIso α' := by dsimp [α', α]; infer_instance
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsLeftDerivedFunctor α'
      (HomotopyCategory.Plus.quasiIso C) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso α')
  letI : (G.rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus).IsRightDerivedFunctor β'
      (HomotopyCategory.Plus.quasiIso D) :=
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso β'
      (by intro I; dsimp [β', β]; infer_instance)
  exact (homotopyPlusAdjunction adj).derived (HomotopyCategory.Plus.quasiIso C)
    (HomotopyCategory.Plus.quasiIso D) α β

end Submission.Lib.HS304DerivedSheaves
