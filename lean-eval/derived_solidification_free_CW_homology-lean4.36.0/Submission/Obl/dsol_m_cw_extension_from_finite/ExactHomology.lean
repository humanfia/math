import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits Functor

universe w w' v v' u u'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
    (F : C ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor commutes naturally with homology of complexes. -/
def exactComplexHomologyIso (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor B (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso F) (fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map f) F)

/-- An exact functor commutes naturally with homology on derived categories. -/
def exactDerivedHomologyIso (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n ≅
      DerivedCategory.homologyFunctor C n ⋙ F := by
  apply (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q (C := C)) (HomologicalComplex.quasiIso C (.up ℤ)) B).preimageIso
  exact (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors B n) ≪≫
    exactComplexHomologyIso F n ≪≫
    isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n).symm F ≪≫
    Functor.associator _ _ _

end Submission.Obl.dsol_m_cw_extension_from_finite
