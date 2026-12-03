import Submission.Obl.hs304_compact_character_class_covariance.AmbientGerm
import Submission.Lib.HS304CharacterGeometry.Model

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance germAmbientPinDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance germAmbientPinTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance germAmbientPinLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The accepted germ comparison and the prescribed native restriction
comparison have literally the same component through actual restriction. -/
theorem punctureGermFunctorIso_app {j : ℕ} (T : Geometry j) (X : TestSpace)
    (b : X.top) (A : (T.duality X).Form) :
    (germFunctorIso T X (puncture X b) (punctureInclusion X b) (punctureInclusion_open X b)).app A.obj =
      restrictedAmbientIso T X b A ≪≫
        (ambientRestrictionIso T X (puncture X b) (punctureInclusion X b)
          (punctureInclusion_open X b)).app A.obj.obj := by
  apply Iso.ext
  dsimp only [germFunctorIso, restrictedAmbientIso, restriction, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, NatTrans.id_app, Functor.mapIso_hom,
    Iso.app_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Functor.map_comp, Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  rfl

/-- Fullness gives the inverse to the ambient presentation of a local map. -/
theorem ambientGermHom_germAmbient {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k) {A B : TestCategory X.top}
    (a : (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B) :
    ambientGermHom T X N k hk (germAmbient T X N k hk a) = a := by
  apply (localInclusion (T.localData N)).map_injective
  dsimp only [ambientGermHom, germAmbient]
  rw [(localInclusion (T.localData N)).map_preimage]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app, Category.comp_id]
  erw [Category.comp_id]

/-- The actual ambient map after a second restriction, for any native
map, without using a supplied composition comparison. -/
theorem doubleGermAmbientIso_map {j : ℕ} (T : Geometry j) (X N V : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (l : C(V.top, N.top)) (hl : Topology.IsOpenEmbedding l) {A B : TestCategory X.top}
    (a : (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B) :
    (doubleGermAmbientIso T X N V k hk l hl).inv.app A ≫
        (localInclusion (T.localData V)).map
          ((T.localTheory.restrict N V l hl).functor.map a) ≫
        (doubleGermAmbientIso T X N V k hk l hl).hom.app B =
      (derivedRestriction (TopCat.ofHom l) hl).map (germAmbient T X N k hk a) := by
  have h := doubleGermAmbientIso_hom T X N V k hk l hl (germAmbient T X N k hk a)
  rw [ambientGermHom_germAmbient T X N k hk a] at h
  exact h

end
end Submission.Obl.hs304_compact_character_class_covariance
