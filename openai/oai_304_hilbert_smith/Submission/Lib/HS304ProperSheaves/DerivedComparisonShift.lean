-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedAcyclicComposition

/-! Shift compatibility for canonical homotopy and derived comparison maps. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Precomposition detects shift compatibility when it detects equality
of natural transformations. This applies in particular to quotient functors. -/
theorem natTrans_commShift_of_precomp
    {C H D : Type*} [Category* C] [Category* H] [Category* D]
    [HasShift C ℤ] [HasShift H ℤ] [HasShift D ℤ]
    (L : C ⥤ H) [L.CommShift ℤ]
    [((whiskeringLeft C H D).obj L).Faithful]
    {F G : H ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    (h : NatTrans.CommShift (whiskerLeft L τ) ℤ) : NatTrans.CommShift τ ℤ := by
  have := h
  constructor
  intro n
  apply ((whiskeringLeft C H D).obj L).map_injective
  ext X
  change (F.commShiftIso n).hom.app (L.obj X) ≫ (τ.app (L.obj X))⟦n⟧' =
    τ.app ((L.obj X)⟦n⟧) ≫ (G.commShiftIso n).hom.app (L.obj X)
  apply (cancel_epi (F.map ((L.commShiftIso n).hom.app X))).mp
  have hn := NatTrans.shift_app_comm (whiskerLeft L τ) n X
  simp only [Functor.commShiftIso_comp_hom_app, whiskerLeft_app, Category.assoc] at hn
  rw [← τ.naturality_assoc] at hn
  exact hn

section HomotopyComparisons

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive]

private def homotopyCompFactorsIso (e : F ⋙ G ≅ H) :
    HomotopyCategory.quotient C (.up ℤ) ⋙
        (F.mapHomotopyCategory (.up ℤ) ⋙ G.mapHomotopyCategory (.up ℤ)) ≅
      HomotopyCategory.quotient C (.up ℤ) ⋙ H.mapHomotopyCategory (.up ℤ) :=
  (associator _ _ _).symm ≪≫
    isoWhiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)) _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft _ (G.mapHomotopyCategoryFactors (.up ℤ)) ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight (Functor.mapHomologicalComplexCompIso e (.up ℤ)) _ ≪≫
    (H.mapHomotopyCategoryFactors (.up ℤ)).symm

private theorem whiskerLeft_homotopyCompIso_hom (e : F ⋙ G ≅ H) :
    whiskerLeft (HomotopyCategory.quotient C (.up ℤ))
      (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom =
        (homotopyCompFactorsIso e).hom := by
  ext K
  simp [homotopyCompFactorsIso, Functor.mapHomotopyCategoryCompIso,
    Functor.mapHomotopyCategoryFactors]
  erw [(G.mapHomotopyCategory (.up ℤ)).map_id, Category.id_comp, Category.id_comp]
  rfl

/-- The canonical composition comparison on homotopy categories commutes with shifts. -/
theorem mapHomotopyCategoryCompIso_commShift (e : F ⋙ G ≅ H) :
    NatTrans.CommShift (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom ℤ := by
  apply natTrans_commShift_of_precomp (HomotopyCategory.quotient C (.up ℤ))
  rw [whiskerLeft_homotopyCompIso_hom]
  dsimp only [homotopyCompFactorsIso, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom]
  infer_instance

private def homotopyPlusCompFactorsIso (e : F ⋙ G ≅ H) :
    (F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus) ⋙ HomotopyCategory.Plus.ι E ≅
      H.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι E :=
  associator _ _ _ ≪≫
    isoWhiskerLeft _ G.mapHomotopyCategoryPlusCompι ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight F.mapHomotopyCategoryPlusCompι _ ≪≫
    associator _ _ _ ≪≫
    isoWhiskerLeft _ (Functor.mapHomotopyCategoryCompIso e (.up ℤ)) ≪≫
    H.mapHomotopyCategoryPlusCompι.symm

private theorem whiskerRight_homotopyPlusCompIso_hom (e : F ⋙ G ≅ H) :
    whiskerRight (Functor.mapHomotopyCategoryPlusCompIso e).hom (HomotopyCategory.Plus.ι E) =
      (homotopyPlusCompFactorsIso e).hom := by
  have h : whiskerRight (Functor.mapHomotopyCategoryPlusCompIso e).hom
      (HomotopyCategory.Plus.ι E) =
      whiskerLeft (HomotopyCategory.Plus.ι C)
        (Functor.mapHomotopyCategoryCompIso e (.up ℤ)).hom :=
    ((HomotopyCategory.plus E).fullyFaithfulι.whiskeringRight _).map_preimage _
  rw [h]
  ext I
  simp [homotopyPlusCompFactorsIso, Functor.mapHomotopyCategoryPlusCompι]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]

/-- The canonical composition comparison on bounded-below homotopy
categories commutes with the chosen shifts. -/
theorem mapHomotopyCategoryPlusCompIso_commShift (e : F ⋙ G ≅ H) :
    NatTrans.CommShift (Functor.mapHomotopyCategoryPlusCompIso e).hom ℤ := by
  have := mapHomotopyCategoryCompIso_commShift e
  refine NatTrans.CommShift.of_comp_faithful (HomotopyCategory.Plus.ι E) ?_
  rw [whiskerRight_homotopyPlusCompIso_hom]
  dsimp only [homotopyPlusCompFactorsIso, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom]
  infer_instance

end HomotopyComparisons

section DerivedComparisons

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D]
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

omit [EnoughInjectives D] in
/-- Deriving an ordinary natural isomorphism gives a comparison
compatible with the canonical derived shifts. -/
theorem derivedPlusNatIso_commShift
    {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (e : F₁ ≅ F₂) :
    NatTrans.CommShift (Submission.Lib.HS304DerivedSheaves.derivedPlusNatIso e).hom ℤ := by
  change NatTrans.CommShift e.hom.rightDerivedFunctorPlus ℤ
  infer_instance

/-- The actual canonical composite derived unit commutes with shifts. -/
theorem derivedCompositionUnit_commShift :
    NatTrans.CommShift (Submission.Lib.HS304DerivedSheaves.derivedCompositionUnit F G) ℤ := by
  let e := Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))
  have he : NatTrans.CommShift e.hom ℤ :=
    mapHomotopyCategoryPlusCompIso_commShift (Iso.refl (F ⋙ G))
  have hi : NatTrans.CommShift e.inv ℤ := NatTrans.CommShift.of_iso_inv e ℤ
  have hq : NatTrans.CommShift (whiskerRight e.inv DerivedCategory.Plus.Qh) ℤ := by
    infer_instance
  unfold Submission.Lib.HS304DerivedSheaves.derivedCompositionUnit
  change NatTrans.CommShift (whiskerRight e.inv DerivedCategory.Plus.Qh ≫ _) ℤ
  infer_instance

/-- The canonical comparison of a derived composite with the composite
of derived functors commutes with shifts. -/
theorem derivedCompositionIso_commShift [F.PreservesInjectiveObjects] :
    NatTrans.CommShift (Submission.Lib.HS304DerivedSheaves.derivedCompositionIso F G).hom ℤ := by
  have := derivedCompositionUnit_commShift F G
  dsimp only [Submission.Lib.HS304DerivedSheaves.derivedCompositionIso,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
  infer_instance

/-- The acyclic-image version of the actual derived-composition
comparison has the same shift compatibility. -/
theorem derivedCompositionIsoOfAcyclic_commShift
    (hG : ∀ L : CochainComplex.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)))) :
    NatTrans.CommShift
      (Submission.Lib.HS304DerivedSheaves.derivedCompositionIsoOfAcyclic F G hG).hom ℤ := by
  have := derivedCompositionUnit_commShift F G
  dsimp only [Submission.Lib.HS304DerivedSheaves.derivedCompositionIsoOfAcyclic,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso]
  infer_instance

/-- The exact-postfunctor comparison retains its canonical shift structure. -/
theorem derivedCompositionIsoOfExactRight_commShift [IsIso G.rightDerivedFunctorPlusUnit] :
    NatTrans.CommShift
      (Submission.Lib.HS304DerivedSheaves.derivedCompositionIsoOfExactRight F G).hom ℤ := by
  exact derivedCompositionIsoOfAcyclic_commShift F G _

end DerivedComparisons

end

end Submission.Lib.HS304ProperSheaves
