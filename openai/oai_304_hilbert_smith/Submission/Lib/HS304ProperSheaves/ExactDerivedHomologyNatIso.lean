-- Adapted from: here:o004
import Submission.Lib.HS304ProperSheaves.ExactDerivedHomology

/-! The natural cohomology comparison for actual exact derived functors. -/

namespace Submission.Lib.HS304ProperSheaves

noncomputable section

open CategoryTheory CategoryTheory.Functor
open scoped Submission.Lib.HS304DerivedSheaves

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Actual D+ cohomology on a localized bounded-below complex is its
ordinary cochain cohomology, naturally in that complex. -/
def cochainPlusHomologyFactors
    (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor C n ≅
      CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (DerivedCategory.Plus.QCompιIso C) _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors C n)

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- The degreewise exact functor commutes naturally with cochain cohomology. -/
def cochainPlusMapHomologyIso (n : ℤ) :
    F.mapCochainComplexPlus ⋙
        (CochainComplex.Plus.ι D ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n) ≅
      (CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) ⋙ F :=
  NatIso.ofComponents (fun L => (L.obj.sc n).mapHomologyIso F) (fun f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map f.hom) F)

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The exact-derived cohomology comparison after precomposition by Q. -/
def exactDerivedHomologyCochainIso (n : ℤ) :
    DerivedCategory.Plus.Q ⋙
        (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n) ≅
      DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.homologyFunctor C n ⋙ F) :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (Submission.Lib.HS304DerivedSheaves.exactDerivedFactors F).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft _ (cochainPlusHomologyFactors D n) ≪≫
      cochainPlusMapHomologyIso F n ≪≫
      isoWhiskerRight (cochainPlusHomologyFactors C n).symm F ≪≫
      Functor.associator _ _ _

/-- The comparison between actual derived cohomology and the original exact
functor is a natural isomorphism on the whole bounded-below derived category. -/
def exactDerivedHomologyNatIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  (Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Plus.Q (C := C))
      (CochainComplex.Plus.quasiIso C) D).preimageIso (exactDerivedHomologyCochainIso F n)

/-- On an actual localized complex, the natural comparison is the original
cochain homology comparison composed with the inverse canonical derived unit. -/
theorem exactDerivedHomologyNatIso_hom_app_Q (n : ℤ) (L : CochainComplex.Plus C) :
    (exactDerivedHomologyNatIso F n).hom.app (DerivedCategory.Plus.Q.obj L) =
      (DerivedCategory.Plus.homologyFunctor D n).map
        ((asIso F.rightDerivedFunctorPlusUnit).inv.app L) ≫
      (cochainPlusHomologyFactors D n).hom.app (F.mapCochainComplexPlus.obj L) ≫
      ((L.obj.sc n).mapHomologyIso F).hom ≫
      F.map ((cochainPlusHomologyFactors C n).inv.app L) := by
  have h : whiskerLeft DerivedCategory.Plus.Q (exactDerivedHomologyNatIso F n).hom =
      (exactDerivedHomologyCochainIso F n).hom :=
    (Localization.fullyFaithfulWhiskeringLeft (DerivedCategory.Plus.Q (C := C))
      (CochainComplex.Plus.quasiIso C) D).map_preimage _
  have hL := congr_app h L
  simpa only [Functor.whiskerLeft_app, exactDerivedHomologyCochainIso,
    Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Submission.Lib.HS304DerivedSheaves.exactDerivedFactors, cochainPlusMapHomologyIso,
    NatIso.ofComponents_hom_app] using hL

/-- The natural cohomology comparison is also compatible with every natural
transformation between the original exact functors. -/
theorem exactDerivedHomologyNatIso_naturality
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G) (n : ℤ) :
    whiskerRight τ.rightDerivedFunctorPlus (DerivedCategory.Plus.homologyFunctor D n) ≫
        (exactDerivedHomologyNatIso G n).hom =
      (exactDerivedHomologyNatIso F n).hom ≫
        whiskerLeft (DerivedCategory.Plus.homologyFunctor C n) τ := by
  apply Localization.natTrans_ext (DerivedCategory.Plus.Q (C := C))
    (CochainComplex.Plus.quasiIso C)
  intro L
  let t := τ.mapCochainComplexPlus.app L
  let UF := asIso F.rightDerivedFunctorPlusUnit
  let UG := asIso G.rightDerivedFunctorPlusUnit
  have hu₀ := τ.rightDerivedFunctorPlus_fac_app L
  change UF.hom.app L ≫ τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj L) =
    DerivedCategory.Plus.Q.map t ≫ UG.hom.app L at hu₀
  have hu : τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj L) ≫ UG.inv.app L =
      UF.inv.app L ≫ DerivedCategory.Plus.Q.map t := by
    calc
      _ = UF.inv.app L ≫ (UF.hom.app L ≫
          τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj L)) ≫ UG.inv.app L := by
        simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = UF.inv.app L ≫ (DerivedCategory.Plus.Q.map t ≫ UG.hom.app L) ≫ UG.inv.app L := by
        rw [hu₀]
      _ = _ := by
        simp only [Category.assoc, Iso.hom_inv_id_app]
        erw [Category.comp_id]
  have hp := (cochainPlusHomologyFactors D n).hom.naturality t
  have hs :
      (CochainComplex.Plus.ι D ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n).map t ≫
          ((L.obj.sc n).mapHomologyIso G).hom =
        ((L.obj.sc n).mapHomologyIso F).hom ≫ τ.app (L.obj.homology n) := by
    change ShortComplex.homologyMap ((L.obj.sc n).mapNatTrans τ) ≫ _ = _
    rw [ShortComplex.homologyMap_mapNatTrans]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    exactDerivedHomologyNatIso_hom_app_Q, Category.assoc]
  change (DerivedCategory.Plus.homologyFunctor D n).map
      (τ.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj L)) ≫
        (DerivedCategory.Plus.homologyFunctor D n).map (UG.inv.app L) ≫ _ = _
  rw [← (DerivedCategory.Plus.homologyFunctor D n).map_comp_assoc, hu,
    (DerivedCategory.Plus.homologyFunctor D n).map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hp, reassoc_of% hs]
  dsimp only [UF]
  erw [τ.naturality]
  rfl

/-- The component of a derived natural transformation between exact functors
is invertible exactly when its ordinary components on all cohomology objects are. -/
theorem exactDerived_natTrans_app_isIso_iff
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (A : DerivedCategory.Plus C) :
    IsIso (τ.rightDerivedFunctorPlus.app A) ↔
      ∀ n : ℤ, IsIso (τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj A)) := by
  rw [DerivedCategory.Plus.isIso_iff]
  apply forall_congr'
  intro n
  have h := congr_app (exactDerivedHomologyNatIso_naturality F τ n) A
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  constructor
  · intro hf
    have hh : IsIso
        ((DerivedCategory.Plus.homologyFunctor D n).map (τ.rightDerivedFunctorPlus.app A) ≫
          (exactDerivedHomologyNatIso G n).hom.app A) := by infer_instance
    rw [h] at hh
    exact (isIso_comp_left_iff _ _).mp hh
  · intro hg
    have hh : IsIso ((exactDerivedHomologyNatIso F n).hom.app A ≫
        τ.app ((DerivedCategory.Plus.homologyFunctor C n).obj A)) := by infer_instance
    rw [← h] at hh
    exact (isIso_comp_right_iff _ _).mp hh

end

end Submission.Lib.HS304ProperSheaves
