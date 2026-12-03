import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]

abbrev singlePlusObject (A : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩

abbrev singlePlusMap {A B : C} (f : A ⟶ B) : singlePlusObject A ⟶ singlePlusObject B :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)

abbrev singleMapPlusIso (F : C ⥤ D) [F.Additive] (A : C) :
    F.mapCochainComplexPlus.obj (singlePlusObject A) ≅ singlePlusObject (F.obj A) :=
  (CochainComplex.Plus.ι D).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app A)

/-- The canonical derived unit on an object in degree zero, for any additive functor. -/
def singleDerivedUnit (F : C ⥤ D) [F.Additive]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (A : C) :
    (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj A) ⟶
      F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A) :=
  DerivedCategory.Plus.Q.map (singleMapPlusIso F A).inv ≫
    F.rightDerivedFunctorPlusUnit.app (singlePlusObject A)

/-- The single-complex comparison commutes with an arbitrary natural transformation. -/
theorem singleMapPlusIso_natTrans {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (A : C) :
    τ.mapCochainComplexPlus.app (singlePlusObject A) =
      (singleMapPlusIso F A).hom ≫ singlePlusMap (τ.app A) ≫
        (singleMapPlusIso G A).inv := by
  apply (CochainComplex.Plus.ι D).map_injective
  simp only [singleMapPlusIso, Functor.map_comp, Functor.preimageIso_hom,
    Functor.preimageIso_inv, Functor.map_preimage]
  exact HomologicalComplex.natTransMapHomologicalComplex_app_single_obj τ
    (ComplexShape.up ℤ) 0 A

/-- The inverse single-complex comparison respects composition of functors. -/
theorem singleMapPlusIso_comp_inv (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (A : C) :
    (singleMapPlusIso (F ⋙ G) A).inv =
      (singleMapPlusIso G (F.obj A)).inv ≫
        G.mapCochainComplexPlus.map (singleMapPlusIso F A).inv := by
  apply (CochainComplex.Plus.ι E).map_injective
  change ((CochainComplex.Plus.ι E).mapIso (singleMapPlusIso (F ⋙ G) A)).inv =
    ((CochainComplex.Plus.ι E).mapIso (singleMapPlusIso G (F.obj A))).inv ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((CochainComplex.Plus.ι D).mapIso (singleMapPlusIso F A)).inv)
  simp only [singleMapPlusIso, Functor.mapIso_inv, Functor.preimageIso_inv, Functor.map_preimage]
  exact HomologicalComplex.singleMapHomologicalComplex_comp_inv_app F G
    (ComplexShape.up ℤ) 0 A

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- Degree-zero units inherit the canonical naturality of the derived unit. -/
theorem singleDerivedUnit_natTrans {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (A : C) :
    singleDerivedUnit F A ≫ τ.rightDerivedFunctorPlus.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj A) =
      (DerivedCategory.Plus.singleFunctor D 0).map (τ.app A) ≫ singleDerivedUnit G A := by
  let Q := DerivedCategory.Plus.Q (C := D)
  have ht : (singleMapPlusIso F A).inv ≫
      τ.mapCochainComplexPlus.app (singlePlusObject A) =
    singlePlusMap (τ.app A) ≫ (singleMapPlusIso G A).inv := by
    rw [singleMapPlusIso_natTrans]
    simp only [Iso.inv_hom_id_assoc]
  change (Q.map (singleMapPlusIso F A).inv ≫ F.rightDerivedFunctorPlusUnit.app (singlePlusObject A)) ≫
      τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj (singlePlusObject A)) =
    Q.map (singlePlusMap (τ.app A)) ≫ (Q.map (singleMapPlusIso G A).inv ≫ _)
  rw [Category.assoc, NatTrans.rightDerivedFunctorPlus_fac_app,
    ← Category.assoc, ← Q.map_comp, ht, Q.map_comp, Category.assoc]

variable [HasDerivedCategory E] [EnoughInjectives D]

/-- The same degree-zero units factor through the ACTUAL composition isomorphism. -/
theorem singleDerivedUnit_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects] (A : C) :
    singleDerivedUnit (F ⋙ G) A ≫
        (derivedCompositionIso F G).hom.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj A) =
      singleDerivedUnit G (F.obj A) ≫ G.rightDerivedFunctorPlus.map (singleDerivedUnit F A) := by
  let Q := DerivedCategory.Plus.Q (C := E)
  let K := singlePlusObject A
  let L := singlePlusObject (F.obj A)
  let e := singleMapPlusIso F A
  let d := singleMapPlusIso G (F.obj A)
  have hn := G.rightDerivedFunctorPlusUnit.naturality e.inv
  change Q.map (G.mapCochainComplexPlus.map e.inv) ≫
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) = _ at hn
  change (Q.map (singleMapPlusIso (F ⋙ G) A).inv ≫ (F ⋙ G).rightDerivedFunctorPlusUnit.app K) ≫
      (derivedCompositionIso F G).hom.app (DerivedCategory.Plus.Q.obj K) =
    (Q.map d.inv ≫ G.rightDerivedFunctorPlusUnit.app L) ≫
      G.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map e.inv ≫ F.rightDerivedFunctorPlusUnit.app K)
  rw [Category.assoc, derivedCompositionIso_hom_fac_cochain,
    singleMapPlusIso_comp_inv, Q.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (Q.map (G.mapCochainComplexPlus.map e.inv)), hn,
    G.rightDerivedFunctorPlus.map_comp]
  simp only [Category.assoc]
  rfl

omit [EnoughInjectives D] in
/-- Exactness makes the canonical degree-zero unit invertible. -/
theorem singleDerivedUnit_isIso (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (A : C) : IsIso (singleDerivedUnit F A) := by
  dsimp only [singleDerivedUnit]
  infer_instance

omit [EnoughInjectives D] in
/-- The exact single-object comparison is inverse to this same canonical unit. -/
theorem singleDerivedUnit_exact_single (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (A : C) : singleDerivedUnit F A ≫ (exactDerivedSingleIso F 0 A).hom = 𝟙 _ := by
  let K := singlePlusObject A
  let e := singleMapPlusIso F A
  let Q := DerivedCategory.Plus.Q (C := D)
  change (Q.map e.inv ≫ F.rightDerivedFunctorPlusUnit.app K) ≫
    (inv (F.rightDerivedFunctorPlusUnit.app K) ≫ Q.map e.hom) = 𝟙 _
  rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, e.inv_hom_id, Q.map_id]

end
end Submission.Obl.hs304_sheet_projector_conjugacy
