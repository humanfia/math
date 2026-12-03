import Submission.Lib.HS304DerivedSheaves.DerivedAdjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives C] [EnoughInjectives D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesHomology]

/-- The actual derived adjunction unit satisfies the original localization
equation. Both derived functors and their comparison units remain fixed. -/
theorem exactDerivedAdjunction_unit_app_quotient (adj : F ⊣ G)
    (K : HomotopyCategory.Plus C) :
    (exactDerivedAdjunction adj).unit.app (DerivedCategory.Plus.Qh.obj K) ≫
      G.rightDerivedFunctorPlus.map ((CategoryTheory.inv F.rightDerivedFunctorPlusUnith).app K) =
    DerivedCategory.Plus.Qh.map ((homotopyPlusAdjunction adj).unit.app K) ≫
      G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) := by
  let α := CategoryTheory.inv F.rightDerivedFunctorPlusUnith
  let β := G.rightDerivedFunctorPlusUnith
  let α' := (Functor.associator _ _ _).inv ≫ Functor.whiskerRight α G.rightDerivedFunctorPlus
  haveI : IsIso α' := by dsimp [α', α]; infer_instance
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsLeftDerivedFunctor α'
      (HomotopyCategory.Plus.quasiIso C) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ (asIso α')
  exact (homotopyPlusAdjunction adj).derivedη_fac_app
    (HomotopyCategory.Plus.quasiIso C) α β K

/-- The same unit equation before passage to the homotopy category. -/
theorem exactDerivedAdjunction_unit_app_cochain (adj : F ⊣ G)
    (K : CochainComplex.Plus C) :
    (exactDerivedAdjunction adj).unit.app (DerivedCategory.Plus.Q.obj K) =
    DerivedCategory.Plus.Q.map ((cochainPlusAdjunction adj).unit.app K) ≫
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  let T := exactDerivedAdjunction adj
  let K' := (HomotopyCategory.Plus.quotient C).obj K
  have h := exactDerivedAdjunction_unit_app_quotient adj K'
  have he : T.unit.app (DerivedCategory.Plus.Qh.obj K') =
      DerivedCategory.Plus.Qh.map ((homotopyPlusAdjunction adj).unit.app K') ≫
        G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K') ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app K') := by
    apply (cancel_mono (G.rightDerivedFunctorPlus.map
      ((CategoryTheory.inv F.rightDerivedFunctorPlusUnith).app K'))).mp
    have hF : F.rightDerivedFunctorPlusUnith.app K' ≫
        (CategoryTheory.inv F.rightDerivedFunctorPlusUnith).app K' = 𝟙 _ := by
      simpa only [NatTrans.comp_app, NatTrans.id_app] using
        congr_app (IsIso.hom_inv_id F.rightDerivedFunctorPlusUnith) K'
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hF]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact h
  apply (cancel_epi ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)).mp
  change (DerivedCategory.Plus.quotientCompQhIso C).hom.app K ≫
    T.unit.app (DerivedCategory.Plus.Q.obj K) = _
  have hn := T.unit.naturality ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)
  dsimp only [Functor.id_map, Functor.comp_map] at hn
  erw [hn]
  erw [he]
  dsimp only [K']
  simp only [homotopyPlusAdjunction, Adjunction.localization_unit_app]
  simp only [Functor.rightDerivedFunctorPlusUnit_app, Functor.map_comp,
    Functor.comp_map, Category.assoc]
  have hq := (DerivedCategory.Plus.quotientCompQhIso C).hom.naturality
    ((cochainPlusAdjunction adj).unit.app K)
  dsimp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hq
  erw [← reassoc_of% hq]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.symm_hom,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc,
    CategoryTheory.Functor.map_id,
    Category.id_comp]
  have hG := G.rightDerivedFunctorPlusUnith.naturality
    (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hG
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hG]

/-- If the ordinary degreewise unit and the right-derived comparison are
invertible on a complex, its actual derived adjunction unit is invertible. -/
theorem exactDerivedAdjunction_unit_isIso_of_cochain (adj : F ⊣ G)
    (K : CochainComplex.Plus C)
    [IsIso ((cochainPlusAdjunction adj).unit.app K)]
    [IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K))] :
    IsIso ((exactDerivedAdjunction adj).unit.app (DerivedCategory.Plus.Q.obj K)) := by
  rw [exactDerivedAdjunction_unit_app_cochain]
  infer_instance

/-- On a single complex, an invertible ordinary unit gives an invertible
degreewise unit. The canonical single-complex comparisons are retained. -/
theorem cochainPlusAdjunction_unit_single_isIso (adj : F ⊣ G) (A : C)
    [IsIso (adj.unit.app A)] :
    IsIso ((cochainPlusAdjunction adj).unit.app
      (⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩ :
        CochainComplex.Plus C)) := by
  haveI : IsIso ((CochainComplex.Plus.ι C).map
      ((cochainPlusAdjunction adj).unit.app
        (⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩ :
          CochainComplex.Plus C))) := by
    change IsIso ((adj.unit.mapHomologicalComplex (ComplexShape.up ℤ)).app
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A))
    rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj]
    infer_instance
  exact isIso_of_reflects_iso _ (CochainComplex.Plus.ι C)

end
end Submission.Obl.hs304_compact_cylinder_neutral
