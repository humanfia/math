-- Adapted from: here:o004
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Submission.Lib.HS304CoefficientSheaf.DerivedExact

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-! An exact additive functor is computed degreewise on bounded-below derived categories. -/

namespace Submission.Lib.HS304DerivedSheaves

open scoped Submission.Lib.HS304DerivedSheaves

open CategoryTheory CategoryTheory.Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

omit [HasDerivedCategory C] [EnoughInjectives C] in
/-- An exact functor sends quasi-isomorphisms of bounded-below complexes
to isomorphisms in the target derived category. -/
theorem exactFunctor_inverts :
    (CochainComplex.Plus.quasiIso C).IsInvertedBy
      (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
  intro K L f hf
  change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map f))
  apply Localization.inverts _ (CochainComplex.Plus.quasiIso D)
  change QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
  have : QuasiIso f.hom := hf
  infer_instance

/-- For an exact functor the canonical derived unit is invertible on every
bounded-below complex, without an injectivity condition on its terms. -/
noncomputable scoped instance exactDerivedUnit_isIso : IsIso F.rightDerivedFunctorPlusUnit := by
  have (K : CochainComplex.Plus C) : IsIso (F.rightDerivedFunctorPlusUnit.app K) :=
    Submission.Lib.HS304CoefficientSheaf.rightDerivedFunctorPlusUnit_isIso_of_exact F K
  exact NatIso.isIso_of_isIso_app _

/-- The same exact comparison on the bounded-below homotopy category. -/
noncomputable scoped instance exactDerivedUnith_isIso : IsIso F.rightDerivedFunctorPlusUnith := by
  have (K : HomotopyCategory.Plus C) : IsIso (F.rightDerivedFunctorPlusUnith.app K) := by
    obtain ⟨K', ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := HomotopyCategory.Plus.quotient C) K
    rw [← NatTrans.isIso_app_iff_of_iso F.rightDerivedFunctorPlusUnith e]
    have h : IsIso (F.rightDerivedFunctorPlusUnit.app K') := inferInstance
    rw [Functor.rightDerivedFunctorPlusUnit_app] at h
    have h₁ := (isIso_comp_left_iff _ _).mp h
    have h₂ := (isIso_comp_left_iff _ _).mp h₁
    exact (isIso_comp_right_iff _ _).mp h₂
  exact NatIso.isIso_of_isIso_app _

/-- The canonical comparison with the degreewise functor. -/
noncomputable def exactDerivedFactors :
    F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ≅
      DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus :=
  asIso F.rightDerivedFunctorPlusUnit

/-- A sheaf or module placed in one degree is sent to its ordinary exact
image in that same degree. This is an isomorphism in the actual derived category. -/
noncomputable def exactDerivedSingleIso (n : ℤ) (X : C) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj X) ≅
      (DerivedCategory.Plus.singleFunctor D n).obj (F.obj X) := by
  let K : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X, n, inferInstance⟩
  let L : CochainComplex.Plus D :=
    ⟨(HomologicalComplex.single D (ComplexShape.up ℤ) n).obj (F.obj X), n, inferInstance⟩
  let e : F.mapCochainComplexPlus.obj K ≅ L :=
    (CochainComplex.Plus.ι D).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app X)
  change F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ≅
    DerivedCategory.Plus.Q.obj L
  exact (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm ≪≫ DerivedCategory.Plus.Q.mapIso e

end Submission.Lib.HS304DerivedSheaves
