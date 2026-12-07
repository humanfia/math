import Submission.Obl.dsol_d1_free_profinite_corepresentable.Flat
import Submission.Obl.dsol_d1_free_profinite_corepresentable.Projective

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory Limits Functor Opposite MonoidalCategory MonoidalClosed

namespace Submission.Obl.dsol_d1_free_profinite_corepresentable

section ExactAdjunction

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (adj : F ⊣ G)

def exactDerivedAdjunction : F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj (.up ℤ)).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ)) _ _

lemma exactDerivedAdjunction_unit_app (K : CochainComplex C ℤ) :
    (exactDerivedAdjunction adj).unit.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
        ((dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj (.up ℤ)).unit.app K) ≫
      G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K) := by
  letI : CatCommSq (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  apply Adjunction.localization_unit_app

include adj in
lemma exactDerivedAdjunction_unit_compat (τ : F ⟶ F) (θ : G ⟶ G)
    (h : ∀ X, adj.unit.app X ≫ θ.app (F.obj X) =
      adj.unit.app X ≫ G.map (τ.app X)) :
    (exactDerivedAdjunction adj).unit ≫ whiskerLeft F.mapDerivedCategory θ.mapDerivedCategory =
      (exactDerivedAdjunction adj).unit ≫ whiskerRight τ.mapDerivedCategory G.mapDerivedCategory := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
  intro K
  let FK := (F.mapHomologicalComplex (.up ℤ)).obj K
  let u := (dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj (.up ℤ)).unit.app K
  have hK : u ≫ (θ.mapHomologicalComplex (.up ℤ)).app FK =
      u ≫ (G.mapHomologicalComplex (.up ℤ)).map ((τ.mapHomologicalComplex (.up ℤ)).app K) := by
    ext i
    exact h (K.X i)
  dsimp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app]
  rw [exactDerivedAdjunction_unit_app]
  erw [Category.assoc, Category.assoc,
    θ.mapDerivedCategory.naturality (F.mapDerivedCategoryFactors.inv.app K),
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Functor.map_comp, Category.assoc]
  rw [← G.mapDerivedCategory.map_comp_assoc, Iso.inv_hom_id_app]
  erw [G.mapDerivedCategory.map_id, Category.id_comp]
  erw [← G.mapDerivedCategoryFactors.inv.naturality_assoc]
  simpa only [u, FK, Functor.comp_map, DerivedCategory.Q.map_comp, Category.assoc] using
    congrArg (fun f => DerivedCategory.Q.map f ≫
      G.mapDerivedCategoryFactors.inv.app FK ≫
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K)) hK

end ExactAdjunction

section AdjunctionEndomorphism

variable {C D : Type*} [Category* C] [Category* D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj in
lemma precomp_bijective_of_mate_iso (τ : F ⟶ F) (θ : G ⟶ G)
    (h : ∀ X, adj.unit.app X ≫ θ.app (F.obj X) =
      adj.unit.app X ≫ G.map (τ.app X))
    (X : C) (Y : D) [IsIso (θ.app Y)] :
    Function.Bijective (fun f : F.obj X ⟶ Y => τ.app X ≫ f) := by
  let e := adj.homEquiv X Y
  have he (f : F.obj X ⟶ Y) : e (τ.app X ≫ f) = e f ≫ θ.app Y := by
    simp only [e, adj.homEquiv_unit, G.map_comp, ← Category.assoc, ← h]
    simp only [Category.assoc]
    rw [θ.naturality]
  have hb : Function.Bijective (fun f : F.obj X ⟶ Y => e (τ.app X ≫ f)) := by
    have eq : (fun f : F.obj X ⟶ Y => e (τ.app X ≫ f)) =
        (fun f => e f ≫ θ.app Y) := funext he
    rw [eq]
    let e' := e.trans (Iso.homCongr (Iso.refl X) (asIso (θ.app Y)))
    have he' : (fun f => e f ≫ θ.app Y) = e' := by
      funext f
      dsimp [e', Iso.homCongr]
      rw [Category.id_comp]
    rw [he']
    exact e'.bijective
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp hb

end AdjunctionEndomorphism

local instance : PreservesFiniteLimits (tensorLeft LightCondensed.P) :=
  P_tensor_preservesFiniteLimits

local instance P_internalHom_preservesFiniteColimits :
    PreservesFiniteColimits (ihom LightCondensed.P) :=
  LightCondensed.Solid.preservesFiniteColimits_ihom_P

/-- The difference endomorphism acts invertibly on derived internal Hom into a solid complex. -/
lemma difference_internalHom_isIso (E : LightCondensed.Solid.DSolid) :
    IsIso ((MonoidalClosed.pre LightCondensed.oneMinusShift).mapDerivedCategory.app
      (LightCondensed.Solid.derivedInclusion.obj E)) := by
  let θ := MonoidalClosed.pre LightCondensed.oneMinusShift
  let H := (ihom LightCondensed.P).mapDerivedCategory
  let K := DerivedCategory.Q.objPreimage E
  let L := (LightCondensed.isSolid.ι.mapHomologicalComplex (.up ℤ)).obj K
  haveI (i : ℤ) : IsIso (((θ.mapHomologicalComplex (.up ℤ)).app L).f i) :=
    (K.X i).property
  haveI : IsIso ((θ.mapHomologicalComplex (.up ℤ)).app L) :=
    HomologicalComplex.Hom.isIso_of_components _
  haveI : IsIso (θ.mapDerivedCategory.app (DerivedCategory.Q.obj L)) := by
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    infer_instance
  let e : LightCondensed.Solid.derivedInclusion.obj E ≅ DerivedCategory.Q.obj L :=
    LightCondensed.Solid.derivedInclusion.mapIso (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
      LightCondensed.isSolid.ι.mapDerivedCategoryFactors.app K
  haveI : IsIso (θ.mapDerivedCategory.app (LightCondensed.Solid.derivedInclusion.obj E) ≫
      H.map e.hom) := by
    rw [← θ.mapDerivedCategory.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map e.hom)

/-- Precomposition by `1 - shift`, tensored with any object, is bijective for maps from its
degree-zero complex into any unbounded derived solid complex. -/
theorem difference_derived_hom_bijective (M : LightCondAb) (E : LightCondensed.Solid.DSolid) :
    Function.Bijective
      (fun f : (DerivedCategory.singleFunctor LightCondAb 0).obj (LightCondensed.P ⊗ M) ⟶
          LightCondensed.Solid.derivedInclusion.obj E =>
        (DerivedCategory.singleFunctor LightCondAb 0).map (LightCondensed.oneMinusShift ▷ M) ≫ f) := by
  let F := tensorLeft LightCondensed.P
  let G := ihom LightCondensed.P
  let adj := ihom.adjunction LightCondensed.P
  let τ := (tensoringLeft LightCondAb).map LightCondensed.oneMinusShift
  let θ := MonoidalClosed.pre LightCondensed.oneMinusShift
  let X := (DerivedCategory.singleFunctor LightCondAb 0).obj M
  let Y := LightCondensed.Solid.derivedInclusion.obj E
  have h (A : LightCondAb) : adj.unit.app A ≫ θ.app (F.obj A) =
      adj.unit.app A ≫ G.map (τ.app A) :=
    MonoidalClosed.coev_app_comp_pre_app A LightCondensed.oneMinusShift
  haveI : IsIso (θ.mapDerivedCategory.app Y) := difference_internalHom_isIso E
  have hd := precomp_bijective_of_mate_iso (exactDerivedAdjunction adj)
    τ.mapDerivedCategory θ.mapDerivedCategory
    (fun A => congrArg (fun η => η.app A) (exactDerivedAdjunction_unit_compat adj τ θ h)) X Y
  let e := (F.mapDerivedCategorySingleFunctor 0).app M
  let c : ((DerivedCategory.singleFunctor LightCondAb 0).obj (LightCondensed.P ⊗ M) ⟶ Y) ≃
      (F.mapDerivedCategory.obj X ⟶ Y) := e.symm.homFromEquiv
  have he (f : (DerivedCategory.singleFunctor LightCondAb 0).obj (LightCondensed.P ⊗ M) ⟶ Y) :
      c ((DerivedCategory.singleFunctor LightCondAb 0).map
        (LightCondensed.oneMinusShift ▷ M) ≫ f) =
      τ.mapDerivedCategory.app X ≫ c f := by
    change e.hom ≫ ((DerivedCategory.singleFunctor LightCondAb 0).map
      (LightCondensed.oneMinusShift ▷ M) ≫ f) =
      τ.mapDerivedCategory.app X ≫ e.hom ≫ f
    rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj]
    dsimp [e, X, τ, F]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  apply (Function.Bijective.of_comp_iff' c.bijective _).mp
  change Function.Bijective
    (fun f : (DerivedCategory.singleFunctor LightCondAb 0).obj (LightCondensed.P ⊗ M) ⟶ Y =>
      c ((DerivedCategory.singleFunctor LightCondAb 0).map
        (LightCondensed.oneMinusShift ▷ M) ≫ f))
  rw [show (fun f => c ((DerivedCategory.singleFunctor LightCondAb 0).map
      (LightCondensed.oneMinusShift ▷ M) ≫ f)) =
        (fun f => τ.mapDerivedCategory.app X ≫ c f) from funext he]
  exact hd.comp c.bijective

end Submission.Obl.dsol_d1_free_profinite_corepresentable
