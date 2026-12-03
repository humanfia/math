-- Adapted from o215/x1007, commit72a5091 (leaf commit7532b0bc), Submission/Obl/hs304_canonical_orbit_spectral_forms/ExactSingleNaturality.lean.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/ExactSingleNaturality.lean.
-- Adapted from: here:o004, session x0111, commit 785901e, Submission/Obl/hs304_local_exclusion/ExactSingleNaturality.lean.
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Naturality of the exact degree-zero/single comparison, for the specific
comparison built from the actual total-derived unit. -/

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The accepted exact single-object comparison intertwines every coefficient map. -/
theorem exactDerivedSingleIso_naturality (n : ℤ) {X Y : C} (f : X ⟶ Y) :
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C n).map f) ≫
      (exactDerivedSingleIso F n Y).hom =
    (exactDerivedSingleIso F n X).hom ≫
      (DerivedCategory.Plus.singleFunctor D n).map (F.map f) := by
  let KX : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X, n, inferInstance⟩
  let KY : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj Y, n, inferInstance⟩
  let LX : CochainComplex.Plus D :=
    ⟨(HomologicalComplex.single D (ComplexShape.up ℤ) n).obj (F.obj X), n, inferInstance⟩
  let LY : CochainComplex.Plus D :=
    ⟨(HomologicalComplex.single D (ComplexShape.up ℤ) n).obj (F.obj Y), n, inferInstance⟩
  let fK : KX ⟶ KY := ObjectProperty.homMk ((HomologicalComplex.single C (ComplexShape.up ℤ) n).map f)
  let fL : LX ⟶ LY := ObjectProperty.homMk
    ((HomologicalComplex.single D (ComplexShape.up ℤ) n).map (F.map f))
  let eX : F.mapCochainComplexPlus.obj KX ≅ LX :=
    (CochainComplex.Plus.ι D).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app X)
  let eY : F.mapCochainComplexPlus.obj KY ≅ LY :=
    (CochainComplex.Plus.ι D).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app Y)
  have he : F.mapCochainComplexPlus.map fK ≫ eY.hom = eX.hom ≫ fL := by
    apply (CochainComplex.Plus.ι D).map_injective
    change (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.single C (ComplexShape.up ℤ) n).map f) ≫
          ((CochainComplex.Plus.ι D).mapIso eY).hom =
      ((CochainComplex.Plus.ι D).mapIso eX).hom ≫
        (HomologicalComplex.single D (ComplexShape.up ℤ) n).map (F.map f)
    simp only [eX, eY, Functor.mapIso_hom, Functor.preimageIso_hom, Functor.map_preimage]
    exact (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.naturality f
  let uX := asIso (F.rightDerivedFunctorPlusUnit.app KX)
  let uY := asIso (F.rightDerivedFunctorPlusUnit.app KY)
  have hu := F.rightDerivedFunctorPlusUnit.naturality fK
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map fK) ≫ uY.hom =
    uX.hom ≫ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map fK) at hu
  change F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map fK) ≫
      (uY.inv ≫ DerivedCategory.Plus.Q.map eY.hom) =
    (uX.inv ≫ DerivedCategory.Plus.Q.map eX.hom) ≫ DerivedCategory.Plus.Q.map fL
  apply (cancel_epi uX.hom).mp
  calc
    _ = (uX.hom ≫ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map fK)) ≫
        uY.inv ≫ DerivedCategory.Plus.Q.map eY.hom := by simp only [Category.assoc]
    _ = (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map fK) ≫ uY.hom) ≫
        uY.inv ≫ DerivedCategory.Plus.Q.map eY.hom := by rw [hu]
    _ = DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map fK) ≫
        DerivedCategory.Plus.Q.map eY.hom := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = DerivedCategory.Plus.Q.map eX.hom ≫ DerivedCategory.Plus.Q.map fL := by
      rw [← CategoryTheory.Functor.map_comp, he, CategoryTheory.Functor.map_comp]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem exactDerivedMap_single_isIso (n : ℤ) {X Y : C} (f : X ⟶ Y)
    [IsIso (F.map f)] :
    IsIso (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C n).map f)) := by
  haveI : IsIso (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C n).map f) ≫
      (exactDerivedSingleIso F n Y).hom) := by
    rw [exactDerivedSingleIso_naturality F n f]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (exactDerivedSingleIso F n Y).hom

end
end Submission.Obl.hs304_compact_character_class_covariance
