-- Adapted from this LOT tree, o168, session x0621, commit
-- 792c6bcb197fa4a341a5e022f1dd0657f73b01df,
-- Submission/Obl/hs304_normalized_reflexive_verdier/ExactModelDescent.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.NormalizedCoefficientBiduality
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304CategoricalForms
noncomputable section

section Arrows
variable {C B : Type*} [Category* C] [Category* B]
    (L : C ⥤ B) (R : B ⥤ C) (s : R ⋙ L ≅ 𝟭 B)

include R s in
/-- A functorial right section represents actual target arrows, not only objects. -/
theorem mapArrow_essSurj_of_section : L.mapArrow.EssSurj where
  mem_essImage f := ⟨Arrow.mk (R.map f.hom), ⟨Arrow.isoMk (s.app f.left) (s.app f.right)
    (s.hom.naturality f.hom).symm⟩⟩

include R s in
theorem mapArrow_op_essSurj_of_section : L.op.mapArrow.EssSurj :=
  mapArrow_essSurj_of_section L.op R.op
    ((Functor.opComp R L).symm ≪≫ (NatIso.op s).symm ≪≫ Functor.opId B)

end Arrows

section Exact
variable {C B : Type*} [Category* C] [Category* B]
    [Preadditive C] [Preadditive B] [HasZeroObject C] [HasZeroObject B]
    [HasShift C ℤ] [HasShift B ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated C] [Pretriangulated B]
    (D : Biduality C) [D.functor.CommShift ℤ] [D.functor.IsTriangulated]
    (L : C ⥤ B) [L.CommShift ℤ] [L.IsTriangulated]
    (R : B ⥤ C) (s : R ⋙ L ≅ 𝟭 B)
    (E : Bᵒᵖ ⥤ B) [E.CommShift ℤ] (e : D.functor ⋙ L ≅ L.op ⋙ E)
    [NatTrans.CommShift e.hom ℤ]

include R s e in
/-- Exactness of the source dual descends through the specified comparison;
the right section represents arrows, so no fraction calculus is assumed. -/
theorem comparisonDual_isTriangulated_of_section : E.IsTriangulated := by
  have := mapArrow_op_essSurj_of_section L R s
  exact Functor.isTriangulated_of_precomp_iso e.symm

end Exact

section Bounded
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (P : ObjectProperty C)
    [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory]

/-- Bounded cohomology is a triangulated condition on the actual coefficient models. -/
theorem boundedCoefficientModels_isTriangulated : (boundedCoefficientModels P).IsTriangulated := by
  dsimp [boundedCoefficientModels, coefficientModelInclusion]
  infer_instance

local instance : (boundedCoefficientModels P).IsTriangulated := boundedCoefficientModels_isTriangulated P

/-- The actual bounded derived quotient has its native shift comparison. -/
abbrev boundedCoefficientDerivedFunctor_commShift : (boundedCoefficientDerivedFunctor P).CommShift ℤ := by
  dsimp [boundedCoefficientDerivedFunctor, modelDerivedFunctor]
  infer_instance

local instance : (boundedCoefficientDerivedFunctor P).CommShift ℤ := boundedCoefficientDerivedFunctor_commShift P

/-- Its native comparison sends distinguished coefficient-model triangles to derived triangles. -/
theorem boundedCoefficientDerivedFunctor_isTriangulated :
    (boundedCoefficientDerivedFunctor P).IsTriangulated := by
  dsimp [boundedCoefficientDerivedFunctor, modelDerivedFunctor]
  infer_instance

variable [EnoughInjectives C] (hP : ∀ X : C, Injective X → P X)

omit [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory] in
/-- Every target arrow is represented on the same actual K-injective right models. -/
def boundedCoefficientRightSection :
    (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory ⥤
      (boundedCoefficientModels P).FullSubcategory := by
  have := boundedCoefficientInjectiveModels_essSurj P hP
  apply rightModels (boundedCoefficientDerivedFunctor P) (boundedCoefficientInjectiveModels P)
  intro X Y
  have : CochainComplex.IsKInjective ((boundedCoefficientModelInclusion P).obj Y.obj).as := Y.property
  exact modelDerivedFunctor_map_bijective (boundedCoefficientModelInclusion P)
    (DerivedCategory.TStructure.t (C := C)).bounded (fun X => X.property) X Y.obj

omit [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory] in
/-- The comparison is the counit of the already constructed right-model equivalence. -/
def boundedCoefficientRightSectionIso :
    boundedCoefficientRightSection P hP ⋙ boundedCoefficientDerivedFunctor P ≅ 𝟭 _ := by
  have := boundedCoefficientInjectiveModels_essSurj P hP
  exact rightModelsComparison (boundedCoefficientDerivedFunctor P) (boundedCoefficientInjectiveModels P) _

omit [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory] in
include hP in
theorem boundedCoefficientDerivedFunctor_mapArrow_essSurj :
    (boundedCoefficientDerivedFunctor P).mapArrow.EssSurj :=
  mapArrow_essSurj_of_section (boundedCoefficientDerivedFunctor P)
    (boundedCoefficientRightSection P hP) (boundedCoefficientRightSectionIso P hP)

omit [HasZeroObject P.FullSubcategory] [HasBinaryBiproducts P.FullSubcategory] in
include hP in
theorem boundedCoefficientDerivedFunctor_op_mapArrow_essSurj :
    (boundedCoefficientDerivedFunctor P).op.mapArrow.EssSurj :=
  mapArrow_op_essSurj_of_section (boundedCoefficientDerivedFunctor P)
    (boundedCoefficientRightSection P hP) (boundedCoefficientRightSectionIso P hP)

variable (D : Biduality (boundedCoefficientModels P).FullSubcategory)
    [D.functor.CommShift ℤ] [D.functor.IsTriangulated]
    (E : ((DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory)ᵒᵖ ⥤
      (DerivedCategory.TStructure.t (C := C)).bounded.FullSubcategory)
    [E.CommShift ℤ]
    (e : D.functor ⋙ boundedCoefficientDerivedFunctor P ≅
      (boundedCoefficientDerivedFunctor P).op ⋙ E)
    [NatTrans.CommShift e.hom ℤ]

include hP e in
/-- Exactness descends to an actual bounded target operation with its specified comparison. -/
theorem boundedCoefficientComparison_isTriangulated : E.IsTriangulated := by
  have := boundedCoefficientDerivedFunctor_isTriangulated P
  exact comparisonDual_isTriangulated_of_section D (boundedCoefficientDerivedFunctor P)
    (boundedCoefficientRightSection P hP) (boundedCoefficientRightSectionIso P hP) E e

end Bounded
end
end Submission.Obl.hs304_local_verdier_theory_exists
