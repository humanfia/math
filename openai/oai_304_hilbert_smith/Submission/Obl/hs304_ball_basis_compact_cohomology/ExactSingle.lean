import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves

noncomputable section

variable (C : Type*) [Category* C] [Abelian C]

/-- Single cochain complexes, kept in the bounded-below category before localization. -/
def singleCochainPlusFunctor (n : ℤ) : C ⥤ CochainComplex.Plus C where
  obj A := ⟨(CochainComplex.singleFunctor C n).obj A, ⟨n, inferInstance⟩⟩
  map f := ObjectProperty.homMk ((CochainComplex.singleFunctor C n).map f)
  map_id A := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor C n).map_id A
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor C n).map_comp f g

variable {C} {D : Type*} [Category* D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- The ordinary single-complex comparison is natural before localization. -/
def singleMapCochainPlusIso (n : ℤ) :
    singleCochainPlusFunctor C n ⋙ F.mapCochainComplexPlus ≅
      F ⋙ singleCochainPlusFunctor D n :=
  NatIso.ofComponents (fun A => (CochainComplex.Plus.ι D).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app A)) (by
      intro A B f
      apply (CochainComplex.Plus.ι D).map_injective
      dsimp only [Functor.preimageIso]
      rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
      exact (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.naturality f)

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  [F.PreservesHomology]

/-- Exact direct images commute naturally with putting a sheaf in a single degree. -/
def exactDerivedSingleFunctorIso (n : ℤ) :
    F ⋙ DerivedCategory.Plus.singleFunctor D n ≅
      DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus :=
  Functor.isoWhiskerRight (singleMapCochainPlusIso F n).symm DerivedCategory.Plus.Q ≪≫
    Functor.isoWhiskerLeft (singleCochainPlusFunctor C n) (exactDerivedFactors F)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
