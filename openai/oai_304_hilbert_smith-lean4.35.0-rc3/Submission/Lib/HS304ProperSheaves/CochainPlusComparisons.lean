-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.DerivedComparisonShift

/-! Canonical identity/composition comparisons on bounded-below cochain complexes. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive]

/-- The actual degreewise identity functor is canonically the identity
on bounded-below cochain complexes. -/
def mapCochainComplexPlusIdIso (C : Type*) [Category* C] [Preadditive C] :
    (𝟭 C).mapCochainComplexPlus ≅ 𝟭 (CochainComplex.Plus C) :=
  ((CochainComplex.plus C).fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (CochainComplex.Plus.ι C) (mapHomologicalComplexIdIso C (.up ℤ)))

/-- An ordinary functor composition isomorphism acts on bounded-below complexes. -/
def mapCochainComplexPlusCompIso (e : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
  ((CochainComplex.plus E).fullyFaithfulι.whiskeringRight _).preimageIso
    (isoWhiskerLeft (CochainComplex.Plus.ι C) (mapHomologicalComplexCompIso e (.up ℤ)))

@[simp] theorem mapCochainComplexPlusIdIso_hom_f
    (L : CochainComplex.Plus C) (i : ℤ) :
    ((mapCochainComplexPlusIdIso C).hom.app L).hom.f i = 𝟙 _ := rfl

@[simp] theorem mapCochainComplexPlusIdIso_inv_f
    (L : CochainComplex.Plus C) (i : ℤ) :
    ((mapCochainComplexPlusIdIso C).inv.app L).hom.f i = 𝟙 _ := rfl

@[simp] theorem mapCochainComplexPlusCompIso_hom_f
    (e : F ⋙ G ≅ H) (L : CochainComplex.Plus C) (i : ℤ) :
    ((mapCochainComplexPlusCompIso e).hom.app L).hom.f i = e.hom.app (L.obj.X i) := rfl

@[simp] theorem mapCochainComplexPlusCompIso_inv_f
    (e : F ⋙ G ≅ H) (L : CochainComplex.Plus C) (i : ℤ) :
    ((mapCochainComplexPlusCompIso e).inv.app L).hom.f i = e.inv.app (L.obj.X i) := rfl

private def cochainPlusCompFactorsIso (e : F ⋙ G ≅ H) :
    (F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus) ⋙ CochainComplex.Plus.ι E ≅
      H.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι E :=
  associator _ _ _ ≪≫
    isoWhiskerLeft _ G.mapCochainComplexPlusCompι ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight F.mapCochainComplexPlusCompι _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft _ (mapHomologicalComplexCompIso e (.up ℤ)) ≪≫
    H.mapCochainComplexPlusCompι.symm

private theorem whiskerRight_cochainPlusCompIso_hom (e : F ⋙ G ≅ H) :
    whiskerRight (mapCochainComplexPlusCompIso e).hom (CochainComplex.Plus.ι E) =
      (cochainPlusCompFactorsIso e).hom := by
  have h : whiskerRight (mapCochainComplexPlusCompIso e).hom (CochainComplex.Plus.ι E) =
      whiskerLeft (CochainComplex.Plus.ι C) (mapHomologicalComplexCompIso e (.up ℤ)).hom :=
    ((CochainComplex.plus E).fullyFaithfulι.whiskeringRight _).map_preimage _
  rw [h]
  ext L i
  simp [cochainPlusCompFactorsIso, Functor.mapCochainComplexPlusCompι]

/-- The canonical composition comparison respects the chosen shifts. -/
theorem mapCochainComplexPlusCompIso_commShift (e : F ⋙ G ≅ H) :
    NatTrans.CommShift (mapCochainComplexPlusCompIso e).hom ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι E) ?_
  rw [whiskerRight_cochainPlusCompIso_hom]
  dsimp only [cochainPlusCompFactorsIso, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom]
  infer_instance

private def cochainPlusIdFactorsIso (C : Type*) [Category* C] [Preadditive C] :
    (𝟭 C).mapCochainComplexPlus ⋙ CochainComplex.Plus.ι C ≅
      𝟭 (CochainComplex.Plus C) ⋙ CochainComplex.Plus.ι C :=
  (𝟭 C).mapCochainComplexPlusCompι ≪≫
    isoWhiskerLeft _ (mapHomologicalComplexIdIso C (.up ℤ)) ≪≫
    (CochainComplex.Plus.ι C).rightUnitor ≪≫
    (CochainComplex.Plus.ι C).leftUnitor.symm

/-- The identity comparison also respects the chosen shifts. -/
theorem mapCochainComplexPlusIdIso_commShift (C : Type*) [Category* C] [Preadditive C] :
    NatTrans.CommShift (mapCochainComplexPlusIdIso C).hom ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι C) ?_
  have he : whiskerRight (mapCochainComplexPlusIdIso C).hom (CochainComplex.Plus.ι C) =
      (cochainPlusIdFactorsIso C).hom := by
    ext L i
    simp [cochainPlusIdFactorsIso, Functor.mapCochainComplexPlusCompι]
  rw [he]
  dsimp only [cochainPlusIdFactorsIso, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom]
  infer_instance

end

end Submission.Lib.HS304ProperSheaves
