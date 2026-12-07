import Mathlib
import ChallengeDeps
open CategoryTheory Limits Functor
noncomputable section
namespace Submission.Obl.dsol_d2_left_adjoint_is_left_derived

universe v₁ v₂ u₁ u₂
variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroMorphisms C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroMorphisms C₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

def mapComplexAdjunction (adj : F ⊣ G) {ι : Type*} (c : ComplexShape ι) :
    F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c where
  unit := {
    app K := { f i := adj.unit.app (K.X i) }
    naturality {K L} f := by ext i; exact adj.unit.naturality (f.f i) }
  counit := {
    app K := { f i := adj.counit.app (K.X i) }
    naturality {K L} f := by ext i; exact adj.counit.naturality (f.f i) }
  left_triangle_components K := by ext i; exact adj.left_triangle_components _
  right_triangle_components K := by ext i; exact adj.right_triangle_components _

section Localization
variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
  (Q₁ : A ⥤ A') (Q₂ : B ⥤ B') (W₂ : MorphismProperty B) [Q₂.IsLocalization W₂]
  {L' : A' ⥤ B'} {R' : B' ⥤ A'} (adj' : L' ⊣ R')
  (β : Q₂ ⋙ R' ≅ R ⋙ Q₁)

def derivedAdjunctionHomEquiv (H : A' ⥤ B') :
    (H ⟶ L') ≃ (Q₁ ⋙ H ⟶ L ⋙ Q₂) :=
  (Iso.homCongr (Iso.refl H) (Functor.rightUnitor L').symm).trans
    (((adj'.whiskerLeft B').homEquiv H (𝟭 B')).symm.trans
      (((Localization.fullyFaithfulWhiskeringLeft Q₂ W₂ B').homEquiv).trans
        ((Iso.homCongr
          ((Functor.associator Q₂ R' H).symm ≪≫
            isoWhiskerRight β H ≪≫ Functor.associator R Q₁ H)
          (Functor.rightUnitor Q₂)).trans
          ((adj.whiskerLeft B').homEquiv (Q₁ ⋙ H) Q₂))))

lemma derivedAdjunctionHomEquiv_app (H : A' ⥤ B') (δ : H ⟶ L') (X : A) :
    (derivedAdjunctionHomEquiv adj Q₁ Q₂ W₂ adj' β H δ).app X =
      H.map (Q₁.map (adj.unit.app X)) ≫
        H.map (β.inv.app (L.obj X)) ≫
          δ.app (R'.obj (Q₂.obj (L.obj X))) ≫ adj'.counit.app (Q₂.obj (L.obj X)) := by
  dsimp [derivedAdjunctionHomEquiv, Adjunction.homEquiv, Adjunction.whiskerLeft,
    Functor.FullyFaithful.homEquiv]
  simp

lemma derivedAdjunctionHomEquiv_naturality
    {H K : A' ⥤ B'} (τ : H ⟶ K) (δ : K ⟶ L') :
    derivedAdjunctionHomEquiv adj Q₁ Q₂ W₂ adj' β H (τ ≫ δ) =
      whiskerLeft Q₁ τ ≫ derivedAdjunctionHomEquiv adj Q₁ Q₂ W₂ adj' β K δ := by
  ext X
  simp only [derivedAdjunctionHomEquiv_app, NatTrans.comp_app, whiskerLeft_app]
  rw [← τ.naturality_assoc, ← τ.naturality_assoc]
  simp only [Category.assoc]
  rfl

include adj W₂ adj' β in
theorem leftDerivedOfAdjunctions :
    ∃ α : Q₁ ⋙ L' ⟶ L ⋙ Q₂, L'.IsRightKanExtension α := by
  let e := derivedAdjunctionHomEquiv adj Q₁ Q₂ W₂ adj' β
  let α := e L' (𝟙 L')
  have he {H : A' ⥤ B'} (δ : H ⟶ L') : e H δ = whiskerLeft Q₁ δ ≫ α := by
    simpa only [Category.comp_id] using
      derivedAdjunctionHomEquiv_naturality adj Q₁ Q₂ W₂ adj' β δ (𝟙 L')
  refine ⟨α, ⟨⟨IsTerminal.ofUniqueHom
    (fun ex => CostructuredArrow.homMk ((e ex.left).symm ex.hom) ?_)
    (fun ex f => ?_)⟩⟩⟩
  · change whiskerLeft Q₁ ((e ex.left).symm ex.hom) ≫ α = ex.hom
    rw [← he, Equiv.apply_symm_apply]
  · apply CostructuredArrow.hom_ext
    apply (e ex.left).injective
    change (e ex.left) f.left = (e ex.left) ((e ex.left).symm ex.hom)
    rw [he, Equiv.apply_symm_apply]
    exact CostructuredArrow.w f

end Localization

theorem leftAdjointIsLeftDerived
    (L : LightCondAb ⥤ LightCondensed.Solid) [L.Additive]
    (adj : L ⊣ LightCondensed.isSolid.ι)
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (adjD : D ⊣ LightCondensed.Solid.derivedInclusion) :
    ∃ α : DerivedCategory.Q ⋙ D ⟶
        L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q,
      D.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso LightCondAb (ComplexShape.up ℤ)) := by
  obtain ⟨α, hα⟩ := leftDerivedOfAdjunctions (mapComplexAdjunction adj (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso LightCondensed.Solid (ComplexShape.up ℤ))
    adjD LightCondensed.isSolid.ι.mapDerivedCategoryFactors
  exact ⟨α, ⟨hα⟩⟩

end Submission.Obl.dsol_d2_left_adjoint_is_left_derived


theorem Submission.dsol_d2_left_adjoint_is_left_derived :
    ∀ (L : CategoryTheory.Functor LightCondAb LightCondensed.Solid) [L.Additive]
      (_adj : CategoryTheory.Adjunction L LightCondensed.isSolid.ι)
      (D : CategoryTheory.Functor LightCondensed.Solid.DLightCondAb LightCondensed.Solid.DSolid)
      (_adjD : CategoryTheory.Adjunction D LightCondensed.Solid.derivedInclusion),
      ∃ α : CategoryTheory.Functor.comp DerivedCategory.Q D ⟶
          CategoryTheory.Functor.comp (L.mapHomologicalComplex (ComplexShape.up ℤ))
            DerivedCategory.Q,
        D.IsLeftDerivedFunctor α
          (HomologicalComplex.quasiIso LightCondAb (ComplexShape.up ℤ)) :=
  Submission.Obl.dsol_d2_left_adjoint_is_left_derived.leftAdjointIsLeftDerived
