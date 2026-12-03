import Submission.Obl.hs304_compact_character_class_covariance.GermAmbientPin
import Submission.Obl.hs304_compact_character_class_covariance.QuotientProjectorComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_proper_germ_quotient_identity

noncomputable section

local instance ambientRepresentativeDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ambientRepresentativeTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance ambientRepresentativeLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- An actual ambient double-restriction roof gives the literal native
GermRep required by the quotient calculus. No compatible local composition
comparison is used to identify its operator. -/
theorem germRep_of_ambient_roof {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hsQ : (supportIn T X U).IsTriangulated]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (W : TestSpace) (l : C(W.top, N.top)) (hl : Topology.IsOpenEmbedding l)
    (hW : (U : Set X.top)ᶜ ⊆ Set.range (k.comp l))
    {A B M : TestCategory X.top} (s : M ⟶ A) (t : M ⟶ B)
    (q : Q.projection.functor.obj A ⟶ Q.projection.functor.obj B)
    (a : (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj)
    (hs : IsIso (Q.projection.functor.map s))
    (hq : Q.projection.functor.map s ≫ q = Q.projection.functor.map t)
    (hd : IsIso ((derivedRestriction (TopCat.ofHom l) hl).map
      ((derivedRestriction (TopCat.ofHom k) hk).map s.hom)))
    (ht : (derivedRestriction (TopCat.ofHom l) hl).map
        ((derivedRestriction (TopCat.ofHom k) hk).map t.hom) =
      (derivedRestriction (TopCat.ofHom l) hl).map
        ((derivedRestriction (TopCat.ofHom k) hk).map s.hom) ≫
          (derivedRestriction (TopCat.ofHom l) hl).map a) :
    GermRep T X (openTestSpace X U) (openTestInclusion X U) N k hk
      Q.projection.functor q (ambientGermHom T X N k hk a) := by
  let S := germFunctor T X N k hk
  let L := (T.localTheory.restrict N W l hl).functor
  let I := localInclusion (T.localData W)
  let R := derivedRestriction (TopCat.ofHom l) hl
  let e := doubleGermAmbientIso T X N W k hk l hl
  let z := ambientGermHom T X N k hk a
  haveI : IsIso (I.map (L.map (S.map s))) :=
    (NatIso.isIso_map_iff e s).mpr hd
  have hsn : IsIso (L.map (S.map s)) := isIso_of_fully_faithful I _
  have hc : e.inv.app A ≫ I.map (L.map z) ≫ e.hom.app B = R.map a :=
    doubleGermAmbientIso_hom T X N W k hk l hl a
  have hF := natIso_transport_roof e.symm s t (R.map a) ht
  change I.map (L.map (S.map t)) =
    I.map (L.map (S.map s)) ≫ e.hom.app A ≫ R.map a ≫ e.inv.app B at hF
  rw [← hc] at hF
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
    Category.comp_id] at hF
  erw [Category.comp_id] at hF
  have htn : L.map (S.map t) = L.map (S.map s) ≫ L.map z := by
    apply I.map_injective
    rw [I.map_comp]
    exact hF
  refine ⟨W, l, hl, ?_, M, s, t, hs, hsn, htn, hq⟩
  simpa only [range_openTestInclusion] using hW

/-- Equality on actual ambient cohomology transfers back to native local
maps through the fixed full-inclusion comparison. -/
theorem ambientGermHom_homology_eq {j : ℕ} (T : Geometry j) (X N : TestSpace)
    (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k) {A B : TestCategory X.top}
    (a a' : (derivedRestriction (TopCat.ofHom k) hk).obj A.obj ⟶
      (derivedRestriction (TopCat.ofHom k) hk).obj B.obj)
    (h : ∀ r : ℤ, (DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a =
      (DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a') :
    ∀ r : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map
        (ambientGermHom T X N k hk a) =
      (localInclusion (T.localData N) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map
          (ambientGermHom T X N k hk a') := by
  intro r
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r
  change H.map ((localInclusion (T.localData N)).map (ambientGermHom T X N k hk a)) =
    H.map ((localInclusion (T.localData N)).map (ambientGermHom T X N k hk a'))
  dsimp only [ambientGermHom]
  rw [(localInclusion (T.localData N)).map_preimage,
    (localInclusion (T.localData N)).map_preimage]
  simp only [H.map_comp]
  have h' : H.map a = H.map a' := h r
  rw [h']

end
end Submission.Obl.hs304_compact_character_class_covariance
