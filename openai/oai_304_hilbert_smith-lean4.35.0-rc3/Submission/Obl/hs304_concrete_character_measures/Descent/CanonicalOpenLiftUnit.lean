-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalOpenLiftUnit.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalOpenSourceLift
import Submission.Obl.hs304_concrete_character_measures.Descent.ProperCoreComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterRefinement Submission.Lib.HS304ProperSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance canonicalLiftUnitDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance canonicalLiftUnitCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance canonicalLiftUnitLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual ambient restriction equation of the canonical global
open lift. Its normalization is the actual derived embedding counit. -/
theorem canonicalOpenLift_ambient_restriction {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (P : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj P) :
    let L := derivedPullback (R := ℝ) (TopCat.ofHom i)
    let ε := Embeddings.derivedInducingImageIso ℝ (TopCat.ofHom i) hi.isEmbedding.isInducing
    let η := nativeCoreOpenAmbientIso T X U i hi
    let m := (canonicalOpenSourceClassEquiv T X U i hi B P).symm a
    L.map (((T.underlyingPush U X i).app B).inv ≫ (testInclusion X.top).map m) =
      (ε.app B.obj).hom ≫ ((nativeInclusionAmbientIso T U).app B).inv ≫
        (localInclusion (T.localData U)).map a ≫ (η.app P).hom := by
  let L := derivedPullback (R := ℝ) (TopCat.ofHom i)
  let ε := Embeddings.derivedInducingImageIso ℝ (TopCat.ofHom i) hi.isEmbedding.isInducing
  let η := nativeCoreOpenAmbientIso T X U i hi
  let J := localInclusion (T.localData U)
  let e := (T.underlyingPush U X i).app B
  let γ := (canonicalOpenAdjunctionIso T X U i hi).app B
  let m := (canonicalOpenSourceClassEquiv T X U i hi B P).symm a
  let Q := (T.push U X i).functor.obj B
  have hm : J.map ((nativeCoreOpenRestriction T X U i hi).map m) =
      J.map γ.hom ≫ J.map a := by
    rw [canonicalOpenSourceClassEquiv_symm_restrict, J.map_comp]
  have hn := η.hom.naturality m
  change J.map ((nativeCoreOpenRestriction T X U i hi).map m) ≫ (η.app P).hom =
    (η.app Q).hom ≫ L.map ((testInclusion X.top).map m) at hn
  have hγ : J.map γ.hom = (η.app Q).hom ≫ L.map e.hom ≫
      (ε.app B.obj).hom ≫ ((nativeInclusionAmbientIso T U).app B).inv := by
    rw [canonicalOpenAdjunctionIso_map]
    simp only [canonicalOpenAdjunctionAmbientIso, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
      whiskerLeft_app, whiskerRight_app, Functor.rightUnitor_hom_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    erw [Category.id_comp]
    rfl
  have hmap : L.map ((testInclusion X.top).map m) = L.map e.hom ≫
      (ε.app B.obj).hom ≫ ((nativeInclusionAmbientIso T U).app B).inv ≫
        J.map a ≫ (η.app P).hom := by
    apply (cancel_epi (η.app Q).hom).mp
    rw [← hn, hm, hγ]
    simp only [Category.assoc]
  change L.map (e.inv ≫ (testInclusion X.top).map m) = _
  rw [L.map_comp, hmap]
  simp only [← L.map_comp_assoc, Iso.inv_hom_id, L.map_id, Category.id_comp]
  rfl

section Adjunction

variable {C B : Type*} [Category* C] [Category* B]
    {L : C ⥤ B} {R : B ⥤ C} (adj : L ⊣ R)

/-- A restricted source class determines its exact map into an actual
right image. This only uses the counit's naturality. -/
theorem right_image_factorization_of_counit {A K : B} {P : C}
    (m : R.obj A ⟶ P) (u : P ⟶ R.obj K) (ρ : A ⟶ K)
    (hρ : L.map m ≫ L.map u ≫ adj.counit.app K = adj.counit.app A ≫ ρ) :
    m ≫ u = R.map ρ := by
  apply ((adj.homEquiv (R.obj A) K).symm).injective
  simpa only [Adjunction.homEquiv_counit, Functor.map_comp, Functor.comp_map, Category.assoc] using
    hρ.trans (adj.counit.naturality ρ).symm

end Adjunction

/-- The canonical global open lift factors through every actual ambient
right-image map by its source transpose. This keeps the literal native
underlyingPush and open-adjunction comparisons. -/
theorem canonicalOpenLift_ambient_factorization {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (B : TestCategory U.top) (P : TestCategory X.top)
    (a : (T.inclusionDuality U).functor.obj B ⟶
      (nativeCoreOpenRestriction T X U i hi).obj P)
    (K : Ambient U.top) (u : P.obj ⟶ (derivedPush (TopCat.ofHom i)).obj K) :
    let p := (canonicalOpenSourceClassEquiv T X U i hi B P).symm a
    ((T.underlyingPush U X i).app B).inv ≫ (testInclusion X.top).map p ≫ u =
      (derivedPush (TopCat.ofHom i)).map
        (((nativeInclusionAmbientIso T U).app B).inv ≫
          (localInclusion (T.localData U)).map a ≫
          ((nativeCoreOpenAmbientIso T X U i hi).app P).hom ≫
          ((derivedPullbackPushforwardAdjunction (R := ℝ) (TopCat.ofHom i)).homEquiv
            P.obj K).symm u) := by
  let adj := derivedPullbackPushforwardAdjunction (R := ℝ) (TopCat.ofHom i)
  let p := (canonicalOpenSourceClassEquiv T X U i hi B P).symm a
  dsimp only
  rw [← Category.assoc]
  apply right_image_factorization_of_counit adj
    (((T.underlyingPush U X i).app B).inv ≫ (testInclusion X.top).map p) u
  rw [canonicalOpenLift_ambient_restriction]
  simp only [Adjunction.homEquiv_counit, Category.assoc]
  rfl

end
end Submission.hs304_concrete_character_measures.Descent
