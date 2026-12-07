import Submission.GlobalSectionsExtRestriction

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits

namespace Submission.Probe.ExtLift

noncomputable section

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
variable (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteColimits R] [R.PreservesInjectiveObjects]
variable (A : C) (B : D)
variable (e : ∀ Y : C, (A ⟶ Y) ≃+ (B ⟶ R.obj Y))
variable (e_naturality : ∀ {Y Z : C} (a : A ⟶ Y) (g : Y ⟶ Z),
  e Z (a ≫ g) = e Y a ≫ R.map g)

lemma extAddEquiv_succ_apply {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (x : Ext A Y (k + 1)) :
    extAddEquiv R A B e e_naturality I (k + 1) x =
      positiveForward R A B e e_naturality I k x := by
  rfl

lemma extAddEquiv_symm_succ_apply {Y : C} (I : InjectiveResolution Y)
    (k : ℕ) (x : Ext B (R.obj Y) (k + 1)) :
    (extAddEquiv R A B e e_naturality I (k + 1)).symm x =
      positiveBackward R A B e e_naturality I k x := by
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem extAddEquiv_resolution_independent {Y : C}
    (I I' : InjectiveResolution Y) (n : ℕ) (x : Ext A Y n) :
    extAddEquiv R A B e e_naturality I n x =
      extAddEquiv R A B e e_naturality I' n x := by
  let φ := descHom I I' (𝟙 Y)
  have h := extAddEquiv_naturality R A B e e_naturality
    I I' (𝟙 Y) φ n x
  simpa using h.symm

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem extAddEquiv_symm_resolution_independent {Y : C}
    (I I' : InjectiveResolution Y) (n : ℕ)
    (x : Ext B (R.obj Y) n) :
    (extAddEquiv R A B e e_naturality I n).symm x =
      (extAddEquiv R A B e e_naturality I' n).symm x := by
  apply (extAddEquiv R A B e e_naturality I n).injective
  rw [AddEquiv.apply_symm_apply]
  rw [extAddEquiv_resolution_independent R A B e e_naturality I I']
  rw [AddEquiv.apply_symm_apply]

universe u₃ v₃

variable {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w} E]
variable (S : D ⥤ E)
variable [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  [S.PreservesInjectiveObjects]
variable [(R ⋙ S).Additive] [PreservesFiniteLimits (R ⋙ S)]
  [PreservesFiniteColimits (R ⋙ S)] [(R ⋙ S).PreservesInjectiveObjects]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
noncomputable def mapInjectiveResolutionCompHom {Y : C}
    (I : InjectiveResolution Y) :
    InjectiveResolution.Hom
      (mapInjectiveResolution' (R ⋙ S) I)
      (mapInjectiveResolution' S (mapInjectiveResolution' R I))
      (𝟙 ((R ⋙ S).obj Y)) where
  hom := 𝟙 _
  ι_f_zero_comp_hom_f_zero := by
    dsimp only [mapInjectiveResolution', mapInjectiveResolution]
    simp only [HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      CochainComplex.single₀ObjXSelf, CochainComplex.single₀_obj_zero,
      Iso.refl_hom, Iso.refl_inv, CochainComplex.single₀_map_f_zero]
    rw [HomologicalComplex.id_f]
    rw [(R ⋙ S).map_id, R.map_id, S.map_id]
    simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def mapInjectiveResolutionCompCocycle {Y : C}
    (I : InjectiveResolution Y) (A' : E) (k : ℕ)
    (f : A' ⟶ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.X (k + 1))
    (hf : f ≫ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    { g : A' ⟶ (mapInjectiveResolution' S
        (mapInjectiveResolution' R I)).cocomplex.X (k + 1) //
      g ≫ (mapInjectiveResolution' S
        (mapInjectiveResolution' R I)).cocomplex.d (k + 1) (k + 2) = 0 } :=
  ⟨f ≫ (mapInjectiveResolutionCompHom R S I).hom.f (k + 1), by
    dsimp [mapInjectiveResolutionCompHom]
    rw [Category.comp_id]
    change f ≫ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.d
      (k + 1) (k + 2) = 0
    exact hf⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
omit [HasExt C] [HasExt D] in
theorem mapInjectiveResolutionComp_extMk {Y : C}
    (I : InjectiveResolution Y) (A' : E) (k : ℕ)
    (f : A' ⟶ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.X (k + 1))
    (hf : f ≫ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    (mapInjectiveResolution' (R ⋙ S) I).extMk f (k + 2) rfl hf =
      (mapInjectiveResolution' S (mapInjectiveResolution' R I)).extMk
        f (k + 2) rfl hf := by
  have h := (mapInjectiveResolution' (R ⋙ S) I).extMk_comp_mk₀
    f (k + 2) rfl hf (mapInjectiveResolutionCompHom R S I)
  simpa [mapInjectiveResolutionCompHom] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
omit [HasExt C] [HasExt D] in
theorem mapInjectiveResolutionComp_extMk_hom {Y : C}
    (I : InjectiveResolution Y) (A' : E) (k : ℕ)
    (f : A' ⟶ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.X (k + 1))
    (hf : f ≫ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.d
      (k + 1) (k + 2) = 0) :
    (mapInjectiveResolution' (R ⋙ S) I).extMk f (k + 2) rfl hf =
      (mapInjectiveResolution' S (mapInjectiveResolution' R I)).extMk
        (f ≫ (mapInjectiveResolutionCompHom R S I).hom.f (k + 1))
        (k + 2) rfl (by
          dsimp [mapInjectiveResolutionCompHom]
          rw [Category.comp_id]
          change f ≫ (mapInjectiveResolution' (R ⋙ S) I).cocomplex.d
            (k + 1) (k + 2) = 0
          exact hf) := by
  have h := (mapInjectiveResolution' (R ⋙ S) I).extMk_comp_mk₀
    f (k + 2) rfl hf (mapInjectiveResolutionCompHom R S I)
  rw [Ext.comp_mk₀_id] at h
  exact h

end

end Submission.Probe.ExtLift

namespace Submission.ExtRestriction

noncomputable section

universe w u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
variable {Y : C} {Z : D} (I : InjectiveResolution Y) (J : InjectiveResolution Z)
variable (A : C) (B : D)
variable (e₀ : (A ⟶ Y) →+ (B ⟶ Z))
variable (e : ∀ n : ℕ, (A ⟶ I.cocomplex.X n) →+ (B ⟶ J.cocomplex.X n))
variable (e_naturality : ∀ {i j : ℕ} (f : A ⟶ I.cocomplex.X i),
  e i f ≫ J.cocomplex.d i j = e j (f ≫ I.cocomplex.d i j))

theorem map_succ_extMk (k : ℕ) (f : A ⟶ I.cocomplex.X (k + 1))
    (hf : f ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    map I J A B e₀ e e_naturality (k + 1)
        (I.extMk f (k + 2) rfl hf) =
      J.extMk (e (k + 1) f) (k + 2) rfl (by
        exact mapped_cocycle I J A B e e_naturality k f hf) := by
  exact positiveMap_extMk I J A B e e_naturality k f hf

end


end Submission.ExtRestriction
