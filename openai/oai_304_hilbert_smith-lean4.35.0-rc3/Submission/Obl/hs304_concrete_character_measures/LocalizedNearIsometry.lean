-- The form-comparison and roof transport arguments reuse this LOT tree,
-- o166/x0899/2ed30d7, QuotientRefinement.lean, on the canonical quotient.
import Submission.Obl.hs304_concrete_character_measures.NearIsometry
import Submission.Obl.hs304_concrete_character_measures.QuotientRefinement

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

local instance localizedNearDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance localizedNearTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance localizedNearLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) {X : TestSpace} {U : Opens X.top}

local instance localizedNearSupport : (supportIn T X U).IsTriangulated :=
  supportIn_isTriangulated T X U

variable (L : LocalizedTheory T X U)

local instance localizedNearProjection :
    L.projection.functor.IsLocalization (supportIn T X U).trW := by
  rw [L.projection_eq]
  infer_instance

theorem canonicalTransportInverts : (supportIn T X U).trW.IsInvertedBy L.projection.functor :=
  fun _ _ s hs => Localization.inverts L.projection.functor (supportIn T X U).trW s hs

/-- Compare the canonical native quotient with any prescribed localized
native duality through their actual projection functors. -/
def canonicalQuotientTransport : ExactDualityFunctor (nativeDuality T X U) L.duality :=
  liftExactDualityFunctor (nativeProjection T X U) L.projection (supportIn T X U).trW
    (canonicalTransportInverts T L)

def canonicalQuotientComparison : DualityFunctor.CompositionComparison
    (nativeProjection T X U).toDualityFunctor
    (canonicalQuotientTransport T L).toDualityFunctor L.projection.toDualityFunctor :=
  liftCompositionComparison (nativeProjection T X U).toDualityFunctor
    L.projection.toDualityFunctor (supportIn T X U).trW (canonicalTransportInverts T L)

/-- The canonical comparison preserves each actual projected form. -/
def canonicalQuotientFormIsometry (A : (T.duality X).Form) :
    ((canonicalQuotientTransport T L).toDualityFunctor.mapForm
      ((nativeProjection T X U).toDualityFunctor.mapForm A)).Isometry
        (L.projection.toDualityFunctor.mapForm A) := by
  let F := parentFunctor (nativeProjection T X U).toDualityFunctor
  let G := parentFunctor (canonicalQuotientTransport T L).toDualityFunctor
  let K := parentFunctor L.projection.toDualityFunctor
  let e := canonicalQuotientComparison T L
  let a := parentForm (T.duality X) A
  let c := F.compositionFormIsometry G a
  let d := (F.comp G).isometryOfNatIso K e.iso e.coherent a
  let z := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ c) d
  refine ⟨e.iso.app A.obj, ?_⟩
  have hhom : z.iso.hom = (e.iso.app A.obj).hom := by
    change 𝟙 _ ≫ (e.iso.app A.obj).hom = _
    exact Category.id_comp _
  have hz := z.preserves
  rw [hhom] at hz
  exact hz

/-- Transport of the canonical germ lift is exactly the given germ lift,
because the same actual roof represents both. -/
theorem canonicalQuotientTransport_germ_hom
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (G : L.Germs) (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    (canonicalQuotientComparison T L).iso.inv.app A ≫
        (canonicalQuotientTransport T L).functor.map (germHom T U hG hb A B f) ≫
        (canonicalQuotientComparison T L).iso.hom.app B = G.hom b hb A B f := by
  let F := canonicalQuotientTransport T L
  let e := (canonicalQuotientComparison T L).iso
  apply G.unique b hb A B f
  obtain ⟨M, s, t, hs, hq, V, l, hl, hcov, he⟩ := germHom_isGerm hG hb f
  let Q := (supportIn T X U).trW.Q
  letI : IsIso (Q.map s) := Localization.inverts Q (supportIn T X U).trW s hs
  letI : IsIso (L.projection.functor.map s) :=
    Localization.inverts L.projection.functor (supportIn T X U).trW s hs
  refine ⟨M, s, t, hs, inferInstance, ?_, V, l, hl, hcov, he⟩
  have hq' : germHom T U hG hb A B f = inv (Q.map s) ≫ Q.map t := by
    rw [hq, isoOfHom_inv_eq_inv T s hs (inferInstance)]
  change e.inv.app A ≫ F.functor.map (germHom T U hG hb A B f) ≫ e.hom.app B = _
  rw [hq']
  exact transportLocalizationRoof Q L.projection.functor F.functor e s t

/-- Pairing preservation only near the closed complement suffices for an
actual isometry on EVERY allowed native localization, with the prescribed
Germs.hom as its exact underlying morphism. -/
theorem localizedGermIsometryOfAgreeNear
    (hG : Submission.Lib.HS304SphereWittInputs.GermLocalization T)
    (G : L.Germs) (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form)
    (u : (restrictedForm T X b A).obj ≅ (restrictedForm T X b A).obj)
    (hnear : AgreeNear T X U b
      (u.hom ≫ (restrictedForm T X b A).pairing.hom ≫
        (T.localTheory.duality (puncture X b)).map u.hom)
      (restrictedForm T X b A).pairing.hom) :
    ∃ g : (elementaryForm L.duality (L.projection.toDualityFunctor.mapForm A)).Isometry
        (elementaryForm L.duality (L.projection.toDualityFunctor.mapForm A)),
      g.iso.hom = G.hom b hb A.obj A.obj u.hom := by
  let F := canonicalQuotientTransport T L
  let e := (canonicalQuotientComparison T L).iso
  let A0 := (nativeProjection T X U).toDualityFunctor.mapForm A
  let A1 := L.projection.toDualityFunctor.mapForm A
  let c := germIsometryOfAgreeNear T hG hb A u hnear
  let c' : (parentForm (nativeDuality T X U) A0).Isometry
      (parentForm (nativeDuality T X U) A0) := ⟨c.iso, c.preserves⟩
  let P := parentFunctor F.toDualityFunctor
  let m := P.mapIsometry c'
  let n := canonicalQuotientFormIsometry T L A
  let n' : (P.mapForm (parentForm (nativeDuality T X U) A0)).Isometry
      (parentForm L.duality A1) := ⟨n.iso, n.preserves⟩
  let z := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ n')
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ m n')
  refine ⟨⟨z.iso, z.preserves⟩, ?_⟩
  change e.inv.app A.obj ≫ F.functor.map (germHom T U hG hb A.obj A.obj u.hom) ≫
    e.hom.app A.obj = G.hom b hb A.obj A.obj u.hom
  exact canonicalQuotientTransport_germ_hom T L hG G b hb A.obj A.obj u.hom

end
end Submission.Obl.hs304_concrete_character_measures
