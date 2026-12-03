-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.CochainPlusComparisons
import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction
import Mathlib.CategoryTheory.Shift.Adjunction

/-! Compatibility of the actual degreewise and derived adjunctions with shifts. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- The actual degreewise adjunction unit factors through the canonical
identity and composition comparisons on bounded-below complexes. -/
theorem cochainPlusAdjunction_unit_eq (adj : F ⊣ G) :
    (Submission.Lib.HS304DerivedSheaves.cochainPlusAdjunction adj).unit =
      (mapCochainComplexPlusIdIso C).inv ≫ adj.unit.mapCochainComplexPlus ≫
        (mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G))).inv := by
  ext L i
  simp [Submission.Lib.HS304DerivedSheaves.cochainPlusAdjunction]

/-- The actual degreewise adjunction unit commutes with the chosen shifts. -/
theorem cochainPlusAdjunction_unit_commShift (adj : F ⊣ G) :
    NatTrans.CommShift (Submission.Lib.HS304DerivedSheaves.cochainPlusAdjunction adj).unit ℤ := by
  let e := mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G))
  let i := mapCochainComplexPlusIdIso C
  have he : NatTrans.CommShift e.hom ℤ :=
    mapCochainComplexPlusCompIso_commShift (Iso.refl (F ⋙ G))
  have hi : NatTrans.CommShift i.hom ℤ := mapCochainComplexPlusIdIso_commShift C
  have he' : NatTrans.CommShift e.inv ℤ := NatTrans.CommShift.of_iso_inv e ℤ
  have hi' : NatTrans.CommShift i.inv ℤ := NatTrans.CommShift.of_iso_inv i ℤ
  rw [cochainPlusAdjunction_unit_eq]
  change NatTrans.CommShift (i.inv ≫ adj.unit.mapCochainComplexPlus ≫ e.inv) ℤ
  infer_instance

/-- The actual degreewise adjunction, including its counit, respects shifts. -/
theorem cochainPlusAdjunction_commShift (adj : F ⊣ G) :
    (Submission.Lib.HS304DerivedSheaves.cochainPlusAdjunction adj).CommShift ℤ :=
  Adjunction.CommShift.mk' _ _ (cochainPlusAdjunction_unit_commShift adj)

private def homotopyAdjunctionUnitFactors (adj : F ⊣ G) :
    HomotopyCategory.Plus.quotient C ⋙ 𝟭 (HomotopyCategory.Plus C) ⟶
      HomotopyCategory.Plus.quotient C ⋙
        (F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus) :=
  (HomotopyCategory.Plus.quotient C).rightUnitor.hom ≫
    (HomotopyCategory.Plus.quotient C).leftUnitor.inv ≫
    whiskerRight (Submission.Lib.HS304DerivedSheaves.cochainPlusAdjunction adj).unit
      (HomotopyCategory.Plus.quotient C) ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft _ G.quotientCompMapHomotopyCategoryPlusIso.inv ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight F.quotientCompMapHomotopyCategoryPlusIso.inv _ ≫
    (Functor.associator _ _ _).hom

private theorem whiskerLeft_homotopyAdjunction_unit (adj : F ⊣ G) :
    whiskerLeft (HomotopyCategory.Plus.quotient C)
      (Submission.Lib.HS304DerivedSheaves.homotopyPlusAdjunction adj).unit =
        homotopyAdjunctionUnitFactors adj := by
  letI : CatCommSq F.mapCochainComplexPlus (HomotopyCategory.Plus.quotient C)
      (HomotopyCategory.Plus.quotient D) F.mapHomotopyCategoryPlus :=
    ⟨F.quotientCompMapHomotopyCategoryPlusIso.symm⟩
  letI : CatCommSq G.mapCochainComplexPlus (HomotopyCategory.Plus.quotient D)
      (HomotopyCategory.Plus.quotient C) G.mapHomotopyCategoryPlus :=
    ⟨G.quotientCompMapHomotopyCategoryPlusIso.symm⟩
  apply NatTrans.ext
  funext L
  change ((Submission.Lib.HS304DerivedSheaves.cochainPlusAdjunction adj).localization
    (HomotopyCategory.Plus.quotient C)
    ((HomologicalComplex.homotopyEquivalences C (.up ℤ)).inverseImage (CochainComplex.Plus.ι C))
    (HomotopyCategory.Plus.quotient D)
    ((HomologicalComplex.homotopyEquivalences D (.up ℤ)).inverseImage (CochainComplex.Plus.ι D))
    F.mapHomotopyCategoryPlus G.mapHomotopyCategoryPlus).unit.app
      ((HomotopyCategory.Plus.quotient C).obj L) = _
  rw [Adjunction.localization_unit_app]
  simp [homotopyAdjunctionUnitFactors]
  rfl

/-- The actual homotopy-category adjunction unit commutes with shifts. -/
theorem homotopyPlusAdjunction_unit_commShift (adj : F ⊣ G) :
    NatTrans.CommShift (Submission.Lib.HS304DerivedSheaves.homotopyPlusAdjunction adj).unit ℤ := by
  have := cochainPlusAdjunction_unit_commShift adj
  have hF : NatTrans.CommShift F.quotientCompMapHomotopyCategoryPlusIso.inv ℤ := by
    infer_instance
  have hG : NatTrans.CommShift G.quotientCompMapHomotopyCategoryPlusIso.inv ℤ := by
    infer_instance
  have : ((whiskeringLeft (CochainComplex.Plus C) (HomotopyCategory.Plus C)
      (HomotopyCategory.Plus C)).obj (HomotopyCategory.Plus.quotient C)).Faithful := by
    constructor
    intro A B α β h
    apply NatTrans.ext
    funext I
    obtain ⟨L, rfl⟩ := I.quotient_obj_surjective
    exact congr_app h L
  apply natTrans_commShift_of_precomp (HomotopyCategory.Plus.quotient C)
  rw [whiskerLeft_homotopyAdjunction_unit]
  dsimp only [homotopyAdjunctionUnitFactors]
  infer_instance

/-- The actual homotopy adjunction, including its counit, respects shifts. -/
theorem homotopyPlusAdjunction_commShift (adj : F ⊣ G) :
    (Submission.Lib.HS304DerivedSheaves.homotopyPlusAdjunction adj).CommShift ℤ :=
  Adjunction.CommShift.mk' _ _ (homotopyPlusAdjunction_unit_commShift adj)

variable [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] [EnoughInjectives D]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private def derivedAdjunctionUnitFactors (adj : F ⊣ G) :
    DerivedCategory.Plus.Qh (C := C) ⋙ 𝟭 (DerivedCategory.Plus C) ⟶
      DerivedCategory.Plus.Qh (C := C) ⋙
        (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
  (DerivedCategory.Plus.Qh (C := C)).rightUnitor.hom ≫
    (DerivedCategory.Plus.Qh (C := C)).leftUnitor.inv ≫
    whiskerRight (Submission.Lib.HS304DerivedSheaves.homotopyPlusAdjunction adj).unit
      (DerivedCategory.Plus.Qh (C := C)) ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft _ G.rightDerivedFunctorPlusUnith ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight F.rightDerivedFunctorPlusUnith _ ≫
    (Functor.associator _ _ _).hom

private theorem whiskerLeft_exactDerivedAdjunction_unit (adj : F ⊣ G) :
    whiskerLeft (DerivedCategory.Plus.Qh (C := C))
      (Submission.Lib.HS304DerivedSheaves.exactDerivedAdjunction adj).unit =
        derivedAdjunctionUnitFactors adj := by
  let α := inv F.rightDerivedFunctorPlusUnith
  let β := G.rightDerivedFunctorPlusUnith
  let α' := (Functor.associator _ _ _).inv ≫ whiskerRight α G.rightDerivedFunctorPlus
  have : IsIso α' := by dsimp [α', α]; infer_instance
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsLeftDerivedFunctor α'
      (HomotopyCategory.Plus.quasiIso C) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso α')
  apply NatTrans.ext
  funext L
  change ((Submission.Lib.HS304DerivedSheaves.homotopyPlusAdjunction adj).derivedη
    (HomotopyCategory.Plus.quasiIso C) α β).app (DerivedCategory.Plus.Qh.obj L) = _
  apply (cancel_mono (G.rightDerivedFunctorPlus.map (α.app L))).mp
  rw [Adjunction.derivedη_fac_app]
  simp only [derivedAdjunctionUnitFactors, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  have hinv : F.rightDerivedFunctorPlusUnith.app L ≫ α.app L = 𝟙 _ :=
    (asIso F.rightDerivedFunctorPlusUnith).hom_inv_id_app L
  simp only [Category.assoc]
  rw [← G.rightDerivedFunctorPlus.map_comp, hinv, G.rightDerivedFunctorPlus.map_id]
  dsimp only [β]
  erw [Category.id_comp, Category.comp_id]

/-- The actual chosen derived adjunction unit is compatible with shifts. -/
theorem exactDerivedAdjunction_unit_commShift (adj : F ⊣ G) :
    NatTrans.CommShift (Submission.Lib.HS304DerivedSheaves.exactDerivedAdjunction adj).unit ℤ := by
  have := homotopyPlusAdjunction_unit_commShift adj
  have : ((whiskeringLeft (HomotopyCategory.Plus C) (DerivedCategory.Plus C)
      (DerivedCategory.Plus C)).obj (DerivedCategory.Plus.Qh (C := C))).Faithful :=
    inferInstanceAs (Localization.whiskeringLeftFunctor' (DerivedCategory.Plus.Qh (C := C))
      (HomotopyCategory.Plus.quasiIso C) (DerivedCategory.Plus C)).Faithful
  apply natTrans_commShift_of_precomp (DerivedCategory.Plus.Qh (C := C))
  rw [whiskerLeft_exactDerivedAdjunction_unit]
  dsimp only [derivedAdjunctionUnitFactors]
  infer_instance

/-- The actual chosen derived adjunction, including its counit, respects shifts. -/
theorem exactDerivedAdjunction_commShift (adj : F ⊣ G) :
    (Submission.Lib.HS304DerivedSheaves.exactDerivedAdjunction adj).CommShift ℤ :=
  Adjunction.CommShift.mk' _ _ (exactDerivedAdjunction_unit_commShift adj)

end

end Submission.Lib.HS304ProperSheaves
