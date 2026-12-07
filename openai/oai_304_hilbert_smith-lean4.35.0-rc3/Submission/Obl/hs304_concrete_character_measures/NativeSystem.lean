-- Reused from LOT o166, session x0614, commit e93eb20, Submission/Obl/hs304_concrete_character_measures/NativeSystem.lean.
import Submission.Obl.hs304_concrete_character_measures.NativeGerms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# The native localization system

Given the shared statements `GermLocalization T` and `OpenWittLocalization T`, the native
Verdier quotients of the geometric test categories form a
`Submission.Lib.HS304CharacterGeometry.LocalizationSystem T`.
-/

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance nativeSystemLocal1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance nativeSystemLocal2 (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance nativeSystemLocal3 {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated :=
  L.triangulated

variable {j : ℕ} (T : Geometry j)

/-- The native localized theory of a nonempty contractible open subset. -/
def nativeLocalizedTheory (hW : Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T)
    (X : TestSpace) (U : Opens X.top) (hne : (U : Set X.top).Nonempty)
    (hc : ContractibleSpace U) : LocalizedTheory T X U where
  supportTriangulated := supportIn_isTriangulated T X U
  duality := nativeDuality T X U
  exact := nativeDuality_isExact T X U
  projection := nativeProjection T X U
  projection_eq := rfl
  wittMap := nativeWittMap T X U
  wittMap_class := nativeWittMap_class T X U
  bijective := nativeWittMap_bijective T X U hW hne hc

variable (hW : Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T)
  {X : TestSpace} {U : Opens X.top} (hne : (U : Set X.top).Nonempty) (hc : ContractibleSpace U)

local instance nativeSystemSupportTriangulated : (supportIn T X U).IsTriangulated :=
  supportIn_isTriangulated T X U

theorem isoOfHom_inv_eq_inv {M A : TestCategory X.top} (s : M ⟶ A)
    (hs : (supportIn T X U).trW s) (h : IsIso ((supportIn T X U).trW.Q.map s)) :
    (Localization.isoOfHom (supportIn T X U).trW.Q (supportIn T X U).trW s hs).inv =
      inv ((supportIn T X U).trW.Q.map s) :=
  IsIso.eq_inv_of_hom_inv_id (Localization.isoOfHom_hom_inv_id _ _ _ _)

theorem hasGerm_iff_isGerm (b : X.top) {A B : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (q : (supportIn T X U).trW.Q.obj A ⟶ (supportIn T X U).trW.Q.obj B) :
    (nativeLocalizedTheory T hW X U hne hc).HasGerm b f q ↔ IsGerm T X U b f q := by
  constructor
  · rintro ⟨M, s, t, hs, hi, hq, V, l, hl, hcov, he⟩
    refine ⟨M, s, t, hs, ?_, V, l, hl, hcov, he⟩
    rw [isoOfHom_inv_eq_inv T s hs hi]
    exact hq
  · rintro ⟨M, s, t, hs, hq, V, l, hl, hcov, he⟩
    have hi : IsIso ((supportIn T X U).trW.Q.map s) :=
      Localization.inverts _ (supportIn T X U).trW s hs
    refine ⟨M, s, t, hs, hi, ?_, V, l, hl, hcov, he⟩
    rw [hq, isoOfHom_inv_eq_inv T s hs hi]
    rfl

theorem restrictedForm_pairing_hom (b : X.top) (A : (T.duality X).Form) :
    (restrictedForm T X b A).pairing.hom =
      (coreRestriction T X b).map A.pairing.hom ≫
        ((punctureFunctor T X b).compare A.obj).hom := by
  change (T.localTheory.restrict X (puncture X b) (punctureInclusion X b)
      (punctureInclusion_open X b)).functor.map
        ((T.inclusionDuality X).functor.map A.pairing.hom ≫
          ((T.inclusionDuality X).toDualityFunctor.compare A.obj).hom) ≫ _ = _
  rw [Functor.map_comp]
  exact Category.assoc _ _ _

set_option maxHeartbeats 2000000 in
theorem germHom_selfAdjoint_aux (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (e : (coreRestriction T X b).obj A.obj ⟶ (coreRestriction T X b).obj A.obj)
    (h0 : e ≫ ((coreRestriction T X b).map A.pairing.hom ≫
        ((punctureFunctor T X b).compare A.obj).hom) =
      ((coreRestriction T X b).map A.pairing.hom ≫
        ((punctureFunctor T X b).compare A.obj).hom) ≫
          (T.localTheory.duality (puncture X b)).map e) :
    germHom T U hG hb A.obj A.obj e ≫
        ((supportIn T X U).trW.Q.map A.pairing.hom ≫
          ((nativeProjection T X U).compare A.obj).hom) =
      ((supportIn T X U).trW.Q.map A.pairing.hom ≫
          ((nativeProjection T X U).compare A.obj).hom) ≫
        (nativeDuality T X U).map (germHom T U hG hb A.obj A.obj e) := by
  have he' : e ≫ (coreRestriction T X b).map A.pairing.hom =
      (coreRestriction T X b).map A.pairing.hom ≫
        (((punctureFunctor T X b).compare A.obj).hom ≫
          (T.localTheory.duality (puncture X b)).map e ≫
            ((punctureFunctor T X b).compare A.obj).inv) := by
    rw [← cancel_mono ((punctureFunctor T X b).compare A.obj).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [Category.assoc] using h0
  have h1 := (germHom_isGerm hG hb e).comp hb (IsGerm.map (T := T) hb A.pairing.hom)
  have h2 := (IsGerm.map (T := T) hb A.pairing.hom).comp hb ((germHom_isGerm hG hb e).dual hb)
  rw [← he'] at h2
  have key := IsGerm.unique hG hb h1 h2
  have key' := congrArg (· ≫ ((nativeProjection T X U).compare A.obj).hom) key
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at key'
  simpa only [Category.assoc] using key'

theorem germHom_selfAdjoint (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (e : (restrictedForm T X b A).obj ⟶ (restrictedForm T X b A).obj)
    (he : (elementaryForm (T.localTheory.duality (puncture X b))
      (restrictedForm T X b A)).SelfAdjoint e) :
    (elementaryForm (nativeDuality T X U)
      ((nativeProjection T X U).toDualityFunctor.mapForm A)).SelfAdjoint
        (germHom T U hG hb A.obj A.obj e) := by
  have h := he
  change e ≫ (restrictedForm T X b A).pairing.hom =
    (restrictedForm T X b A).pairing.hom ≫ (T.localTheory.duality (puncture X b)).map e at h
  rw [restrictedForm_pairing_hom] at h
  exact germHom_selfAdjoint_aux T hG b hb A e h

set_option maxHeartbeats 2000000 in
theorem germHom_isometry_aux (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (u : (coreRestriction T X b).obj A.obj ⟶ (coreRestriction T X b).obj A.obj)
    (h0 : u ≫ ((coreRestriction T X b).map A.pairing.hom ≫
        ((punctureFunctor T X b).compare A.obj).hom) ≫
          (T.localTheory.duality (puncture X b)).map u =
      (coreRestriction T X b).map A.pairing.hom ≫
        ((punctureFunctor T X b).compare A.obj).hom) :
    germHom T U hG hb A.obj A.obj u ≫
        ((supportIn T X U).trW.Q.map A.pairing.hom ≫
          ((nativeProjection T X U).compare A.obj).hom) ≫
        (nativeDuality T X U).map (germHom T U hG hb A.obj A.obj u) =
      (supportIn T X U).trW.Q.map A.pairing.hom ≫
          ((nativeProjection T X U).compare A.obj).hom := by
  have he' : u ≫ (coreRestriction T X b).map A.pairing.hom ≫
      (((punctureFunctor T X b).compare A.obj).hom ≫
          (T.localTheory.duality (puncture X b)).map u ≫
            ((punctureFunctor T X b).compare A.obj).inv) =
      (coreRestriction T X b).map A.pairing.hom := by
    rw [← cancel_mono ((punctureFunctor T X b).compare A.obj).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [Category.assoc] using h0
  have h1 := (germHom_isGerm hG hb u).comp hb
    ((IsGerm.map (T := T) hb A.pairing.hom).comp hb ((germHom_isGerm hG hb u).dual hb))
  rw [he'] at h1
  have key := IsGerm.unique hG hb h1 (IsGerm.map (T := T) hb A.pairing.hom)
  have key' := congrArg (· ≫ ((nativeProjection T X U).compare A.obj).hom) key
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at key'
  simpa only [Category.assoc] using key'

theorem germHom_comp_eq_id (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (b : X.top) (hb : b ∈ U) (A : TestCategory X.top)
    (u v : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj A) (h : u ≫ v = 𝟙 _) :
    germHom T U hG hb A A u ≫ germHom T U hG hb A A v = 𝟙 _ := by
  rw [← germHom_comp hG hb, h, germHom_id hG hb]

/-- The canonical lift of a punctured isometry is an isometry of the quotient form. -/
def germIsometry (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (f : (elementaryForm (T.localTheory.duality (puncture X b))
      (restrictedForm T X b A)).Isometry
        (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A))) :
    (elementaryForm (nativeDuality T X U)
      ((nativeProjection T X U).toDualityFunctor.mapForm A)).Isometry
        (elementaryForm (nativeDuality T X U)
          ((nativeProjection T X U).toDualityFunctor.mapForm A)) where
  iso :=
    { hom := germHom T U hG hb A.obj A.obj f.iso.hom
      inv := germHom T U hG hb A.obj A.obj f.iso.inv
      hom_inv_id := germHom_comp_eq_id T hG b hb A.obj f.iso.hom f.iso.inv f.iso.hom_inv_id
      inv_hom_id := germHom_comp_eq_id T hG b hb A.obj f.iso.inv f.iso.hom f.iso.inv_hom_id }
  preserves := by
    have h := f.preserves
    change f.iso.hom ≫ (restrictedForm T X b A).pairing.hom ≫
      (T.localTheory.duality (puncture X b)).map f.iso.hom =
        (restrictedForm T X b A).pairing.hom at h
    rw [restrictedForm_pairing_hom] at h
    exact germHom_isometry_aux T hG b hb A f.iso.hom h

variable (X U) in
/-- The canonical germ lifts of the native localized theory. -/
def nativeGerms (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T) :
    letI := (nativeLocalizedTheory T hW X U hne hc).supportTriangulated
    (nativeLocalizedTheory T hW X U hne hc).Germs where
  hom _ hb A B := germHom T U hG hb A B
  identity _ hb A := germHom_id hG hb A
  composition _ hb _ _ _ f g := germHom_comp hG hb f g
  on_map _ hb _ _ f := germHom_map hG hb f
  represents b hb A B f :=
    (hasGerm_iff_isGerm T hW hne hc b f _).2 (germHom_isGerm hG hb f)
  unique b hb A B f q hq :=
    germHom_unique hG hb ((hasGerm_iff_isGerm T hW hne hc b f q).1 hq)
  selfAdjoint b hb A e he := germHom_selfAdjoint T hG b hb A e he
  isometry b hb A f := ⟨germIsometry T hG b hb A f, rfl⟩

end

variable {j : ℕ} (T : Geometry j)

/-- **The native localization system**, given the shared germ and Witt localization
statements. -/
noncomputable def nativeLocalizationSystem (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (hW : Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T) :
    LocalizationSystem T where
  localize X U hne hc := nativeLocalizedTheory T hW X.space U hne hc
  germs X U hne hc := nativeGerms T hW X.space U hne hc hG

theorem nonempty_localizationSystem
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (hW : Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T) :
    Nonempty (LocalizationSystem T) :=
  ⟨nativeLocalizationSystem T hG hW⟩

end Submission.Obl.hs304_concrete_character_measures
