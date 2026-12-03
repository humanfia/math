import Submission.Obl.hs304_compact_character_class_covariance.AmbientModelPush
import Submission.Obl.hs304_compact_character_class_covariance.NativePushEndpoint
import Submission.Obl.hs304_compact_character_class_covariance.AmbientRepresentatives
import Submission.Obl.hs304_compact_character_class_covariance.QuotientPushRoofs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory TopologicalSpace Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_proper_germ_quotient_identity

noncomputable section

local instance modelPushGermDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance modelPushGermTests (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance modelPushGermLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- A source support roof and a global model square produce an actual
target punctured representative of the pushed quotient arrow. -/
theorem pushed_model_germRep {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (g : C(X.top, Y.top)) (hg : IsClosedMap g)
    (U : Opens X.top) (V : Opens Y.top) (hUV : Set.MapsTo g U V)
    (Q : LocalizedTheory T X U) (R : LocalizedTheory T Y V)
    [hsQ : (supportIn T X U).IsTriangulated] [hsR : (supportIn T Y V).IsTriangulated]
    (K : Intermediates.QuotientPush T X Y g U V Q R)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : IsOpenEmbedding k)
    (hpre : g ⁻¹' (V : Set Y.top)ᶜ ⊆ Set.range k) (b : X.top) (hb : b ∉ Set.range k)
    {A M : TestCategory X.top} (s t : M ⟶ A) (hs : (supportIn T X U).trW s)
    (q : End (Q.projection.functor.obj A))
    (hq : Q.projection.functor.map s ≫ q = Q.projection.functor.map t)
    {O : Ambient X.top} (m : O ⟶ A.obj) (p : End O)
    [hmN : IsIso ((derivedRestriction (TopCat.ofHom k) hk).map m)]
    (hsN : IsIso ((derivedRestriction (TopCat.ofHom k) hk).map s.hom))
    (htN : (derivedRestriction (TopCat.ofHom k) hk).map t.hom =
      (derivedRestriction (TopCat.ofHom k) hk).map s.hom ≫
        LocalModel.projector (derivedRestriction (TopCat.ofHom k) hk) m p)
    (B : TestCategory Y.top) (u : (T.push X Y g).functor.obj A ≅ B)
    {P : Ambient Y.top} (n : P ⟶ B.obj) (r : End P)
    (c : (derivedPush (TopCat.ofHom g)).obj O ≅ P)
    (hm : (derivedPush (TopCat.ofHom g)).map m ≫
        ((((T.underlyingPush X Y g).app A).symm ≪≫ (testInclusion Y.top).mapIso u).hom) = c.hom ≫ n)
    (hp : (derivedPush (TopCat.ofHom g)).map p ≫ c.hom = c.hom ≫ r)
    [hn : IsIso ((derivedRestriction (TopCat.ofHom (punctureInclusion Y (g b)))
      (punctureInclusion_open Y (g b))).map n)] :
    GermRep T Y (openTestSpace Y V) (openTestInclusion Y V)
      (puncture Y (g b)) (punctureInclusion Y (g b)) (punctureInclusion_open Y (g b))
      R.projection.functor
      (R.projection.functor.map u.inv ≫ quotientPushMap T X Y g U V Q R K q ≫
        R.projection.functor.map u.hom)
      (ambientGermHom T Y (puncture Y (g b)) (punctureInclusion Y (g b))
        (punctureInclusion_open Y (g b))
        (LocalModel.projector
          (derivedRestriction (TopCat.ofHom (punctureInclusion Y (g b)))
            (punctureInclusion_open Y (g b))) n r)) := by
  let v := ((T.underlyingPush X Y g).app A).symm ≪≫ (testInclusion Y.top).mapIso u
  obtain ⟨W, hVW, hbW, hsW, hnW, htW⟩ := exists_push_model_roof_neighborhood
    X Y N g hg k hk (V : Set Y.top)ᶜ hpre b hb s.hom t.hom m p n r v c hm hp hsN htN
  letI := hnW
  obtain ⟨hdW, heW⟩ := nativePush_endpoint_roof T X Y g W s t B u
    (LocalModel.projector (restrictTo W) n r) hsW htW
  let d := (T.push X Y g).functor.map s ≫ u.hom
  let e := (T.push X Y g).functor.map t ≫ u.hom
  let N' := puncture Y (g b)
  let i := punctureInclusion Y (g b)
  let hi := punctureInclusion_open Y (g b)
  have hW : (W : Set Y.top) ⊆ Set.range i := by
    intro y hy
    refine ⟨⟨y, ?_⟩, rfl⟩
    show y ≠ g b
    intro h
    exact hbW (h ▸ hy)
  let l := openRangeLift Y N' i hi W hW
  let hl := openRangeLift_isOpenEmbedding Y N' i hi W hW
  let Z := openSpace Y W
  have hcover : (V : Set Y.top)ᶜ ⊆ Set.range (i.comp l) := by
    rw [show i.comp l = (⟨Subtype.val, continuous_subtype_val⟩ : C(Z.top, Y.top)) from
      openRangeLift_comp Y N' i hi W hW]
    intro y hy
    exact ⟨⟨y, hVW hy⟩, rfl⟩
  let F := restrictTo W
  let I := derivedRestriction (TopCat.ofHom i) hi
  let L := derivedRestriction (TopCat.ofHom l) hl
  let H := I ⋙ L
  let ρ : H ≅ F := openRangeRestrictionIso Y N' i hi W hW
  haveI : IsIso (H.map n) := by
    change IsIso (L.map (I.map n))
    infer_instance
  have hdH : IsIso (H.map d.hom) := (NatIso.isIso_map_iff ρ d.hom).mpr hdW
  have hH := LocalModel.transfer_roof F (𝟭 _) H
    (Functor.rightUnitor F ≪≫ ρ.symm) n r d.hom e.hom heW
  have hH' : L.map (I.map e.hom) =
      L.map (I.map d.hom) ≫ L.map (LocalModel.projector I n r) := by
    rw [LocalModel.map_projector I L n r]
    exact hH
  let J := R.projection.functor
  let P' := (T.push X Y g).functor
  letI := projection_isLocalization T Y V R
  haveI : IsIso (J.map (P'.map s)) := Localization.inverts J (supportIn T Y V).trW _
    (push_trW T X Y g U V hUV s hs)
  have hdJ : IsIso (J.map d) := by
    change IsIso (J.map (P'.map s ≫ u.hom))
    rw [J.map_comp]
    infer_instance
  have hpush := quotientPushMap_roof_square T X Y g U V Q R K s t q hq
  have hq' : J.map d ≫ (J.map u.inv ≫ quotientPushMap T X Y g U V Q R K q ≫ J.map u.hom) =
      J.map e := by
    dsimp only [d, e]
    rw [J.map_comp, J.map_comp]
    simp only [Category.assoc]
    rw [← J.map_comp_assoc u.hom u.inv, u.hom_inv_id, J.map_id, Category.id_comp]
    simpa only [J, P', Category.assoc] using
      congrArg (fun z => z ≫ J.map u.hom) hpush
  exact germRep_of_ambient_roof T Y V R N' i hi Z l hl hcover d e _
    (LocalModel.projector I n r) hdJ hq' hdH hH'

end
end Submission.Obl.hs304_compact_character_class_covariance
