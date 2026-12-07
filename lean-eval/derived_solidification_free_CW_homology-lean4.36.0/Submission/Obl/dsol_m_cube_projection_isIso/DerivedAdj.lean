import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_d2_left_adjoint_is_left_derived
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.RealVanishing

/-!
# Derived tensor-hom adjunction for `P`

For an adjunction `T ⊣ R` of exact endofunctors of an abelian category, with endomorphisms
`τ : T ⟶ T` and `ρ : R ⟶ R` related by the mate identity, precomposition with `τ` on maps
`T X ⟶ Z` in the derived category is bijective whenever `ρ` is an isomorphism at `Z`.

Applied to `tensorLeft P ⊣ ihom P` and `σ = 1 - shift`: for every complex `E` of solid objects,
precomposition with `σ ▷ X` (in degree `0`) is bijective on maps into `derivedInclusion E`.
This is the derived form of the solidity of `E`.
-/

set_option linter.style.haveILetI false

open CategoryTheory Limits Functor

namespace Submission.Obl.dsol_m_cube_projection_isIso

universe w v u

section DerivedAdj

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]
  {T R : 𝒜 ⥤ 𝒜} [T.Additive] [R.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R] (adj : T ⊣ R)

noncomputable def derivedAdj : T.mapDerivedCategory ⊣ R.mapDerivedCategory := by
  let _ : CatCommSq (T.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
    DerivedCategory.Q T.mapDerivedCategory := ⟨T.mapDerivedCategoryFactors.symm⟩
  let _ : CatCommSq (R.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
    DerivedCategory.Q R.mapDerivedCategory := ⟨R.mapDerivedCategoryFactors.symm⟩
  exact (Submission.Obl.dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj
    (ComplexShape.up ℤ)).localization DerivedCategory.Q
    (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ)) T.mapDerivedCategory R.mapDerivedCategory

lemma derivedAdj_unit_app (K : CochainComplex 𝒜 ℤ) :
    (derivedAdj adj).unit.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((Submission.Obl.dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj
        (ComplexShape.up ℤ)).unit.app K) ≫
        R.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) := by
  let _ : CatCommSq (T.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
    DerivedCategory.Q T.mapDerivedCategory := ⟨T.mapDerivedCategoryFactors.symm⟩
  let _ : CatCommSq (R.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
    DerivedCategory.Q R.mapDerivedCategory := ⟨R.mapDerivedCategoryFactors.symm⟩
  exact Adjunction.localization_unit_app _ _ _ _ _ _ _ _

variable {adj} (τ : T ⟶ T) (ρ : R ⟶ R)
  (hτρ : ∀ X : 𝒜, adj.unit.app X ≫ R.map (τ.app X) = adj.unit.app X ≫ ρ.app (T.obj X))

include hτρ in
lemma derived_mate :
    (derivedAdj adj).unit ≫ Functor.whiskerRight (NatTrans.mapDerivedCategory τ) R.mapDerivedCategory =
      (derivedAdj adj).unit ≫ Functor.whiskerLeft T.mapDerivedCategory (NatTrans.mapDerivedCategory ρ) := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso 𝒜 (ComplexShape.up ℤ))
  intro K
  have hC : (Submission.Obl.dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj
        (ComplexShape.up ℤ)).unit.app K ≫
        (R.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K) =
      (Submission.Obl.dsol_d2_left_adjoint_is_left_derived.mapComplexAdjunction adj
        (ComplexShape.up ℤ)).unit.app K ≫
        (NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℤ)).app
          ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
    ext i
    exact hτρ (K.X i)
  have nat1 : ∀ {X Y : CochainComplex 𝒜 ℤ} (f : X ⟶ Y),
      R.mapDerivedCategoryFactors.inv.app X ≫ R.mapDerivedCategory.map (DerivedCategory.Q.map f) =
        DerivedCategory.Q.map ((R.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
          R.mapDerivedCategoryFactors.inv.app Y :=
    fun f => (R.mapDerivedCategoryFactors.inv.naturality f).symm
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    derivedAdj_unit_app, Category.assoc]
  have nat2 := (NatTrans.mapDerivedCategory ρ).naturality (T.mapDerivedCategoryFactors.inv.app K)
  simp only [Functor.comp_obj] at nat2
  rw [nat2, NatTrans.mapDerivedCategory_app_Q_obj τ, NatTrans.mapDerivedCategory_app_Q_obj ρ]
  rw [← Functor.map_comp, Iso.inv_hom_id_app_assoc, Functor.map_comp, reassoc_of% (nat1 _)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← DerivedCategory.Q.map_comp_assoc, hC, DerivedCategory.Q.map_comp_assoc]


include hτρ in
lemma precomp_bijective (A Z : DerivedCategory 𝒜)
    [IsIso ((NatTrans.mapDerivedCategory ρ).app Z)] :
    Function.Bijective
      (fun g : T.mapDerivedCategory.obj A ⟶ Z => (NatTrans.mapDerivedCategory τ).app A ≫ g) := by
  let e := (derivedAdj adj).homEquiv A Z
  have key : ∀ g : T.mapDerivedCategory.obj A ⟶ Z,
      e ((NatTrans.mapDerivedCategory τ).app A ≫ g) = e g ≫ (NatTrans.mapDerivedCategory ρ).app Z := by
    intro g
    have hm := congr_app (derived_mate τ ρ hτρ) A
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hm
    simp only [e, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    rw [reassoc_of% hm, (NatTrans.mapDerivedCategory ρ).naturality]
  have hpost : Function.Bijective
      (fun h : A ⟶ R.mapDerivedCategory.obj Z => h ≫ (NatTrans.mapDerivedCategory ρ).app Z) := by
    refine ⟨fun a b hab => ?_, fun h => ⟨h ≫ inv ((NatTrans.mapDerivedCategory ρ).app Z), by simp⟩⟩
    simpa using congrArg (· ≫ inv ((NatTrans.mapDerivedCategory ρ).app Z)) hab
  have hfun : (fun g : T.mapDerivedCategory.obj A ⟶ Z => (NatTrans.mapDerivedCategory τ).app A ≫ g) =
      e.symm ∘ (fun h : A ⟶ R.mapDerivedCategory.obj Z =>
        h ≫ (NatTrans.mapDerivedCategory ρ).app Z) ∘ e := by
    funext g
    apply e.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact key g
  rw [hfun]
  exact e.symm.bijective.comp (hpost.comp e.bijective)

include hτρ in
lemma single_precomp_bijective (X : 𝒜) (Z : DerivedCategory 𝒜)
    [IsIso ((NatTrans.mapDerivedCategory ρ).app Z)] :
    Function.Bijective
      (fun g : (DerivedCategory.singleFunctor 𝒜 0).obj (T.obj X) ⟶ Z =>
        (DerivedCategory.singleFunctor 𝒜 0).map (τ.app X) ≫ g) := by
  let θ := (T.mapDerivedCategorySingleFunctor 0).app X
  have hτ : (DerivedCategory.singleFunctor 𝒜 0).map (τ.app X) =
      θ.inv ≫ (NatTrans.mapDerivedCategory τ).app ((DerivedCategory.singleFunctor 𝒜 0).obj X) ≫
        θ.hom := by
    rw [NatTrans.mapDerivedCategory_app_singleFunctor_obj]
    simp [θ]
  have h1 : Function.Bijective
      (fun g : (DerivedCategory.singleFunctor 𝒜 0).obj (T.obj X) ⟶ Z => θ.hom ≫ g) :=
    ⟨fun a b hab => by simpa using congrArg (θ.inv ≫ ·) hab,
      fun h => ⟨θ.inv ≫ h, by simp⟩⟩
  have h3 : Function.Bijective
      (fun g : T.mapDerivedCategory.obj ((DerivedCategory.singleFunctor 𝒜 0).obj X) ⟶ Z =>
        θ.inv ≫ g) :=
    ⟨fun a b hab => by simpa using congrArg (θ.hom ≫ ·) hab,
      fun h => ⟨θ.hom ≫ h, by simp⟩⟩
  have hfun : (fun g : (DerivedCategory.singleFunctor 𝒜 0).obj (T.obj X) ⟶ Z =>
        (DerivedCategory.singleFunctor 𝒜 0).map (τ.app X) ≫ g) =
      (fun g => θ.inv ≫ g) ∘
        (fun g => (NatTrans.mapDerivedCategory τ).app ((DerivedCategory.singleFunctor 𝒜 0).obj X) ≫ g) ∘
        (fun g => θ.hom ≫ g) := by
    funext g
    simp [hτ]
  rw [hfun]
  exact h3.comp ((precomp_bijective τ ρ hτρ _ Z).comp h1)

/-- `ρ` induces an isomorphism on `Q L` when it is an isomorphism in each degree of `L`. -/
lemma isIso_mapDerivedCategory_app_Q_obj (L : CochainComplex 𝒜 ℤ)
    (hL : ∀ i, IsIso (ρ.app (L.X i))) :
    IsIso ((NatTrans.mapDerivedCategory ρ).app (DerivedCategory.Q.obj L)) := by
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  have : IsIso ((NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℤ)).app L) := by
    have : ∀ i, IsIso (((NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℤ)).app L).f i) :=
      fun i => hL i
    apply HomologicalComplex.Hom.isIso_of_components
  infer_instance

end DerivedAdj


section Solid

open MonoidalCategory MonoidalClosed LightCondensed LightCondensed.Solid

lemma tensorLeftP_preservesFiniteLimits : PreservesFiniteLimits (tensorLeft P) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (tensorLeft P)).1
    inferInstance S hS).1, inferInstance⟩

attribute [local instance] tensorLeftP_preservesFiniteLimits

/-- Whiskering `1 - shift` on the right: the endomorphism `σ ▷ -` of `P ⊗ -`. -/
noncomputable def oneMinusShiftTensor : tensorLeft P ⟶ tensorLeft P where
  app X := oneMinusShift ▷ X
  naturality X Y f := by
    exact whisker_exchange oneMinusShift f

lemma oneMinusShift_mate (X : LightCondAb) :
    (ihom.adjunction P).unit.app X ≫ (ihom P).map (oneMinusShiftTensor.app X) =
      (ihom.adjunction P).unit.app X ≫ (MonoidalClosed.pre oneMinusShift).app (P ⊗ X) := by
  have h1 := MonoidalClosed.curry_pre_app oneMinusShift (𝟙 (P ⊗ X))
  rw [Category.comp_id] at h1
  change (ihom.coev P).app X ≫ (ihom P).map (oneMinusShift ▷ X) =
    (ihom.coev P).app X ≫ (MonoidalClosed.pre oneMinusShift).app (P ⊗ X)
  rw [← MonoidalClosed.curry_eq, ← h1, MonoidalClosed.curry_eq]
  simp

lemma isIso_pre_derivedInclusion (E : DSolid) :
    IsIso ((NatTrans.mapDerivedCategory (MonoidalClosed.pre oneMinusShift)).app
      (derivedInclusion.obj E)) := by
  obtain ⟨K, ⟨eK⟩⟩ : ∃ K : CochainComplex Solid ℤ, Nonempty (DerivedCategory.Q.obj K ≅ E) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso E⟩⟩
  let e : derivedInclusion.obj E ≅
      DerivedCategory.Q.obj ((isSolid.ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    derivedInclusion.mapIso eK.symm ≪≫ isSolid.ι.mapDerivedCategoryFactors.app K
  have hL : IsIso ((NatTrans.mapDerivedCategory (MonoidalClosed.pre oneMinusShift)).app
      (DerivedCategory.Q.obj ((isSolid.ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) :=
    isIso_mapDerivedCategory_app_Q_obj _ _ (fun i => (K.X i).property)
  have := (NatTrans.mapDerivedCategory (MonoidalClosed.pre oneMinusShift)).naturality e.hom
  have h : (NatTrans.mapDerivedCategory (MonoidalClosed.pre oneMinusShift)).app
      (derivedInclusion.obj E) = (ihom P).mapDerivedCategory.map e.hom ≫
        (NatTrans.mapDerivedCategory (MonoidalClosed.pre oneMinusShift)).app
          (DerivedCategory.Q.obj ((isSolid.ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
        (ihom P).mapDerivedCategory.map e.inv := by
    rw [reassoc_of% this, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [h]
  infer_instance

/-- Precomposition with `σ ▷ X` is bijective on maps from `P ⊗ X` (placed in degree `0`) into
the derived inclusion of any complex of solid objects. -/
theorem single_oneMinusShift_precomp_bijective (X : LightCondAb) (E : DSolid) :
    Function.Bijective
      (fun g : (DerivedCategory.singleFunctor LightCondAb 0).obj (P ⊗ X) ⟶ derivedInclusion.obj E =>
        (DerivedCategory.singleFunctor LightCondAb 0).map (oneMinusShift ▷ X) ≫ g) := by
  haveI := isIso_pre_derivedInclusion E
  exact single_precomp_bijective (adj := ihom.adjunction P) oneMinusShiftTensor
    (MonoidalClosed.pre oneMinusShift) oneMinusShift_mate X (derivedInclusion.obj E)

end Solid

end Submission.Obl.dsol_m_cube_projection_isIso
