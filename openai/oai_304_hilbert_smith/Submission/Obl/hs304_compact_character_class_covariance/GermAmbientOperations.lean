import Submission.Obl.hs304_compact_character_class_covariance.GermAmbientPin

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance germAmbientOpsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance germAmbientOpsTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance germAmbientOpsLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

theorem germAmbient_map {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    {A B : TestCategory X.top} (f : A ⟶ B) :
    germAmbient T X N k hk ((germFunctor T X N k hk).map f) =
      (derivedRestriction (TopCat.ofHom k) hk).map f.hom := by
  dsimp only [germAmbient]
  rw [germFunctor_map_eq T X N k hk f]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]

theorem germAmbient_comp {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    {A B D : TestCategory X.top}
    (a : (germFunctor T X N k hk).obj A ⟶ (germFunctor T X N k hk).obj B)
    (b : (germFunctor T X N k hk).obj B ⟶ (germFunctor T X N k hk).obj D) :
    germAmbient T X N k hk (a ≫ b) =
      germAmbient T X N k hk a ≫ germAmbient T X N k hk b := by
  dsimp only [germAmbient]
  rw [Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]

theorem germAmbient_conjugate {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    {A : TestCategory X.top} (d : A ≅ A)
    (a : End ((germFunctor T X N k hk).obj A)) :
    germAmbient T X N k hk
        ((germFunctor T X N k hk).map d.inv ≫ a ≫ (germFunctor T X N k hk).map d.hom) =
      (derivedRestriction (TopCat.ofHom k) hk).map d.inv.hom ≫ germAmbient T X N k hk a ≫
        (derivedRestriction (TopCat.ofHom k) hk).map d.hom.hom := by
  rw [germAmbient_comp T X N k hk _ _, germAmbient_comp T X N k hk _ _,
    germAmbient_map T X N k hk d.inv, germAmbient_map T X N k hk d.hom]

end
end Submission.Obl.hs304_compact_character_class_covariance
