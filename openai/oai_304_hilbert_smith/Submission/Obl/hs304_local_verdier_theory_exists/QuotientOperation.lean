import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedBiduality

/-! Descend the actual ordinary coefficient operations using preservation of
native quasi-isomorphisms on their cochain representatives. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
noncomputable section
variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory B]
    (P : ObjectProperty C) (Q : ObjectProperty B)
    (F : P.FullSubcategory ⥤ Q.FullSubcategory) [F.Additive]

/-- Cochain quasi-isomorphism preservation gives the same statement on native
homotopy classes through their actual quotient comparisons. -/
theorem coefficientHomotopyOperation_map_isIso
    (hF : ∀ ⦃I J : CochainComplex P.FullSubcategory ℤ⦄ (g : I ⟶ J),
      IsIso (DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map g)) →
      IsIso (DerivedCategory.Q.map ((Q.ι.mapHomologicalComplex (.up ℤ)).map
        ((F.mapHomologicalComplex (.up ℤ)).map g))))
    {K L : HomotopyCategory P.FullSubcategory (.up ℤ)} (f : K ⟶ L)
    (hf : IsIso ((coefficientModelInclusion P ⋙ DerivedCategory.Qh).map f)) :
    IsIso ((coefficientModelInclusion Q ⋙ DerivedCategory.Qh).map
      ((F.mapHomotopyCategory (.up ℤ)).map f)) := by
  let q := HomotopyCategory.quotient P.FullSubcategory (.up ℤ)
  obtain ⟨g, hg⟩ := q.map_surjective f
  have hf' : IsIso ((coefficientModelInclusion P ⋙ DerivedCategory.Qh).map (q.map g)) := by
    rw [hg]
    exact hf
  have hg' : IsIso (DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map g)) :=
    (NatIso.isIso_map_iff (coefficientModelQuotientDerivedComparison P) g).mp hf'
  have hout := (NatIso.isIso_map_iff (coefficientModelQuotientDerivedComparison Q)
    ((F.mapHomologicalComplex (.up ℤ)).map g)).mpr (hF g hg')
  rw [← hg]
  exact hout

variable (hBound : ∀ K : (boundedCoefficientModels P).FullSubcategory,
  boundedCoefficientModels Q ((F.mapHomotopyCategory (.up ℤ)).obj K.obj))

/-- Restrict the same actual ordinary operation by cohomological bounds. -/
def boundedCoefficientOperation :
    (boundedCoefficientModels P).FullSubcategory ⥤ (boundedCoefficientModels Q).FullSubcategory :=
  (boundedCoefficientModels Q).lift
    ((boundedCoefficientModels P).ι ⋙ F.mapHomotopyCategory (.up ℤ)) hBound

variable (hF : ∀ ⦃I J : CochainComplex P.FullSubcategory ℤ⦄ (g : I ⟶ J),
  IsIso (DerivedCategory.Q.map ((P.ι.mapHomologicalComplex (.up ℤ)).map g)) →
  IsIso (DerivedCategory.Q.map ((Q.ι.mapHomologicalComplex (.up ℤ)).map
    ((F.mapHomologicalComplex (.up ℤ)).map g))))

include hF in
/-- The ordinary operation sends the actual native localization denominators
to isomorphisms in the target bounded derived category. -/
theorem boundedCoefficientOperation_map_isIso
    {K L : (boundedCoefficientModels P).FullSubcategory} (f : K ⟶ L)
    (hf : IsIso ((boundedCoefficientDerivedFunctor P).map f)) :
    IsIso ((boundedCoefficientDerivedFunctor Q).map
      ((boundedCoefficientOperation P Q F hBound).map f)) := by
  apply (ObjectProperty.isIso_hom_iff _).mp
  exact coefficientHomotopyOperation_map_isIso P Q F hF f.hom
    ((ObjectProperty.isIso_hom_iff _).mpr hf)

variable [EnoughInjectives C] (hP : ∀ X : C, Injective X → P X)

/-- Localize the ACTUAL termwise operation into native bounded derived objects. -/
def derivedCoefficientOperation :
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory ⥤
      (DerivedCategory.TStructure.t (C := B)).bounded.FullSubcategory := by
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  let W := (MorphismProperty.isomorphisms
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory).inverseImage
      (boundedCoefficientDerivedFunctor P)
  let S := boundedCoefficientOperation P Q F hBound ⋙ boundedCoefficientDerivedFunctor Q
  have hS : W.IsInvertedBy S := fun _ _ f hf =>
    boundedCoefficientOperation_map_isIso P Q F hBound hF f hf
  exact Localization.lift S hS (boundedCoefficientDerivedFunctor P)

/-- Its specified natural model comparison, with the actual quotient functors. -/
def derivedCoefficientOperationFac :
    boundedCoefficientDerivedFunctor P ⋙ derivedCoefficientOperation P Q F hBound hF hP ≅
      boundedCoefficientOperation P Q F hBound ⋙ boundedCoefficientDerivedFunctor Q := by
  letI := boundedCoefficientDerivedFunctor_isLocalization P hP
  exact Localization.fac _ _ (boundedCoefficientDerivedFunctor P)

end
end Submission.Obl.hs304_local_verdier_theory_exists
