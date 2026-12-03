import Submission.Obl.hs304_compact_source_germ_calculus.Bookkeeping
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance ambientGermChoice (X : TopCat.{0}) : HasDerivedCategory.{1} (RealSheaf X) :=
  derivedChoice X
local instance ambientGermTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance ambientGermLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Regard an actual ambient restricted morphism as a morphism in the
specified full local category, using the accepted germ comparison. -/
def ambientGermHom {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k) {A B : TestCategory X.top}
    (a : (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj) :
    (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B :=
  (localInclusion (T.localData N)).preimage
    ((germFunctorIso T X N k hk).hom.app A ≫ a ≫ (germFunctorIso T X N k hk).inv.app B)

theorem germAmbient_ambientGermHom {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k) {A B : TestCategory X.top}
    (a : (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj) :
    germAmbient T X N k hk (ambientGermHom T X N k hk a) = a := by
  dsimp only [germAmbient, ambientGermHom]
  rw [Functor.map_preimage]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id a

/-- The specified local restriction, after full inclusion, is actual
derived restriction. -/
def localRestrictionAmbientIso {j : ℕ} (T : Geometry j) (N V : TestSpace)
    (l : C(V.top, N.top)) (hl : IsOpenEmbedding l) :
    (T.localTheory.restrict N V l hl).functor ⋙ localInclusion (T.localData V) ≅
      localInclusion (T.localData N) ⋙ derivedRestriction (TopCat.ofHom l) hl :=
  T.localTheory.restrictionUnderlying N V l hl ≪≫
    Functor.isoWhiskerLeft (localInclusion (T.localData N)) (ambientRestrictionIso T N V l hl)

/-- The same comparison after two successive open restrictions of core
objects. It uses no compatibility of duality comparison maps. -/
def doubleGermAmbientIso {j : ℕ} (T : Geometry j) (X N V : TestSpace)
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (l : C(V.top, N.top)) (hl : IsOpenEmbedding l) :
    germFunctor T X N k hk ⋙
        ((T.localTheory.restrict N V l hl).functor ⋙ localInclusion (T.localData V)) ≅
      (testInclusion X.top ⋙ derivedRestriction (TopCat.ofHom k) hk) ⋙
        derivedRestriction (TopCat.ofHom l) hl :=
  Functor.isoWhiskerLeft (germFunctor T X N k hk) (localRestrictionAmbientIso T N V l hl) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (germFunctorIso T X N k hk) (derivedRestriction (TopCat.ofHom l) hl)

theorem doubleGermAmbientIso_hom {j : ℕ} (T : Geometry j) (X N V : TestSpace)
    (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (l : C(V.top, N.top)) (hl : IsOpenEmbedding l) {A B : TestCategory X.top}
    (a : (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj) :
    (doubleGermAmbientIso T X N V k hk l hl).inv.app A ≫
        (localInclusion (T.localData V)).map
          ((T.localTheory.restrict N V l hl).functor.map (ambientGermHom T X N k hk a)) ≫
        (doubleGermAmbientIso T X N V k hk l hl).hom.app B =
      (derivedRestriction (TopCat.ofHom l) hl).map a := by
  let R := derivedRestriction (TopCat.ofHom l) hl
  let e := localRestrictionAmbientIso T N V l hl
  let z := ambientGermHom T X N k hk a
  have hn := e.hom.naturality z
  change (localInclusion (T.localData V)).map
        ((T.localTheory.restrict N V l hl).functor.map z) ≫ e.hom.app _ =
      e.hom.app _ ≫ R.map ((localInclusion (T.localData N)).map z) at hn
  dsimp only [doubleGermAmbientIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  change R.map ((germFunctorIso T X N k hk).inv.app A) ≫ e.inv.app _ ≫
      (localInclusion (T.localData V)).map
        ((T.localTheory.restrict N V l hl).functor.map z) ≫ e.hom.app _ ≫
      R.map ((germFunctorIso T X N k hk).hom.app B) = R.map a
  erw [reassoc_of% hn]
  erw [Iso.inv_hom_id_app_assoc]
  rw [← R.map_comp_assoc, ← R.map_comp]
  apply congrArg R.map
  simpa only [germAmbient, z, Category.assoc] using
    germAmbient_ambientGermHom T X N k hk a

/-- Transport a representing roof through any natural isomorphism. -/
theorem natIso_transport_roof {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {A B M : C} (s : M ⟶ A) (t : M ⟶ B)
    (a : F.obj A ⟶ F.obj B) (ht : F.map t = F.map s ≫ a) :
    G.map t = G.map s ≫ e.inv.app A ≫ a ≫ e.hom.app B := by
  calc
    G.map t = e.inv.app M ≫ F.map t ≫ e.hom.app B := by
      rw [← e.inv.naturality_assoc, e.inv_hom_id_app, Category.comp_id]
    _ = e.inv.app M ≫ F.map s ≫ a ≫ e.hom.app B := by rw [ht, Category.assoc]
    _ = G.map s ≫ e.inv.app A ≫ a ≫ e.hom.app B := by rw [e.inv.naturality_assoc]

/-- The accepted native germ calculus represents every actual ambient
local morphism by core arrows, preserving its exact open-support denominator. -/
theorem ambient_germ_roof {j : ℕ} (T : Geometry j) (hT : GermLocalization T)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (hZ : (Set.range i)ᶜ ⊆ Set.range k) (A B : TestCategory X.top)
    (a : (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj) :
    ∃ (V : TestSpace) (l : C(V.top, N.top)) (hl : IsOpenEmbedding l),
      (Set.range i)ᶜ ⊆ Set.range (k.comp l) ∧
      ∃ (M : TestCategory X.top) (s : M ⟶ A) (t : M ⟶ B),
        (openSupport X U i).trW s ∧
        IsIso ((derivedRestriction (TopCat.ofHom l) hl).map
          ((derivedRestriction (TopCat.ofHom k) hk).map s.hom)) ∧
        (derivedRestriction (TopCat.ofHom l) hl).map
            ((derivedRestriction (TopCat.ofHom k) hk).map t.hom) =
          (derivedRestriction (TopCat.ofHom l) hl).map
              ((derivedRestriction (TopCat.ofHom k) hk).map s.hom) ≫
            (derivedRestriction (TopCat.ofHom l) hl).map a := by
  let z := ambientGermHom T X N k hk a
  obtain ⟨V, l, hl, hV, M, s, t, hs, hiso, ht⟩ :=
    (hT X U i hi N k hk hZ).1 A B z
  refine ⟨V, l, hl, hV, M, s, t, hs, ?_, ?_⟩
  · letI := hiso
    have hf : IsIso
        ((germFunctor T X N k hk ⋙
          ((T.localTheory.restrict N V l hl).functor ⋙ localInclusion (T.localData V))).map s) := by
      change IsIso ((localInclusion (T.localData V)).map
        ((T.localTheory.restrict N V l hl).functor.map ((germFunctor T X N k hk).map s)))
      infer_instance
    exact (NatIso.isIso_map_iff (doubleGermAmbientIso T X N V k hk l hl) s).mp hf
  · have hF := congrArg (localInclusion (T.localData V)).map ht
    rw [Functor.map_comp] at hF
    have hG := natIso_transport_roof (doubleGermAmbientIso T X N V k hk l hl) s t
      ((localInclusion (T.localData V)).map ((T.localTheory.restrict N V l hl).functor.map z)) hF
    change (derivedRestriction (TopCat.ofHom l) hl).map
        ((derivedRestriction (TopCat.ofHom k) hk).map t.hom) =
      (derivedRestriction (TopCat.ofHom l) hl).map
          ((derivedRestriction (TopCat.ofHom k) hk).map s.hom) ≫
        ((doubleGermAmbientIso T X N V k hk l hl).inv.app A ≫
          (localInclusion (T.localData V)).map
            ((T.localTheory.restrict N V l hl).functor.map (ambientGermHom T X N k hk a)) ≫
          (doubleGermAmbientIso T X N V k hk l hl).hom.app B) at hG
    rw [doubleGermAmbientIso_hom] at hG
    exact hG

end
end Submission.Obl.hs304_compact_character_class_covariance
