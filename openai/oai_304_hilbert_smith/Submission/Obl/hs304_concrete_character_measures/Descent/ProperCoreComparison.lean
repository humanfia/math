-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ProperCoreComparison.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CompactFactorization
import Submission.Obl.hs304_open_core_image_duality.ProperImage

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance properCoreDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance properCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance properCoreLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j)

local instance nativeInclusionFull (X : TestSpace) :
    (T.inclusionDuality X).functor.Full :=
  (Submission.Obl.hs304_open_core_image_duality.systemComparisonFullyFaithful
    T.localTheory T.duality T.inclusionDuality T.inclusionUnderlying X).full
local instance nativeInclusionFaithful (X : TestSpace) :
    (T.inclusionDuality X).functor.Faithful :=
  (Submission.Obl.hs304_open_core_image_duality.systemComparisonFullyFaithful
    T.localTheory T.duality T.inclusionDuality T.inclusionUnderlying X).faithful

/-- This is the actual ambient inclusion comparison, before any proper
or duality-compatible comparison is selected. -/
def nativeInclusionAmbientIso (X : TestSpace) :
    (T.inclusionDuality X).functor ⋙ localInclusion (T.localData X) ≅
      testInclusion X.top :=
  Functor.isoWhiskerRight (T.inclusionUnderlying X) (localInclusion (T.localData X))

private def properSourceAmbientIso (X Y : TestSpace) (f : C(X.top, Y.top)) :
    ((T.push X Y f).functor ⋙ (T.inclusionDuality Y).functor) ⋙
      localInclusion (T.localData Y) ≅ testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.push X Y f).functor (nativeInclusionAmbientIso T Y) ≪≫
    T.underlyingPush X Y f

private def properTargetAmbientIso (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) :
    ((T.inclusionDuality X).functor ⋙
      (T.localTheory.proper X Y f hf).functor) ⋙ localInclusion (T.localData Y) ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom f) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (T.inclusionDuality X).functor
      (T.localTheory.properUnderlying X Y f hf) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (nativeInclusionAmbientIso T X) _

/-- Canonical comparison of core and local proper push, lifted from
exactly the specified underlying ambient push comparisons. It carries
no assertion of duality compatibility. -/
def nativeProperInclusionIso (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) :
    (T.push X Y f).functor ⋙ (T.inclusionDuality Y).functor ≅
      (T.inclusionDuality X).functor ⋙ (T.localTheory.proper X Y f hf).functor :=
  ((Functor.whiskeringRight _ _ _).obj
    (localInclusion (T.localData Y))).preimageIso
      (properSourceAmbientIso T X Y f ≪≫ (properTargetAmbientIso T X Y f hf).symm)

/-- The canonical comparison has exactly the ambient proper-push square. -/
theorem nativeProperInclusionIso_map (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f) (B : TestCategory X.top) :
    (localInclusion (T.localData Y)).map
        ((nativeProperInclusionIso T X Y f hf).app B).hom ≫
      ((T.localTheory.properUnderlying X Y f hf).app
        ((T.inclusionDuality X).functor.obj B)).hom ≫
      (derivedPush (TopCat.ofHom f)).map
        ((nativeInclusionAmbientIso T X).app B).hom =
      ((nativeInclusionAmbientIso T Y).app ((T.push X Y f).functor.obj B)).hom ≫
        ((T.underlyingPush X Y f).app B).hom := by
  have hm := congrArg (fun a => a.app B)
    (((Functor.whiskeringRight _ _ _).obj (localInclusion (T.localData Y))).map_preimage
      ((properSourceAmbientIso T X Y f).hom ≫ (properTargetAmbientIso T X Y f hf).inv))
  change (localInclusion (T.localData Y)).map
      ((nativeProperInclusionIso T X Y f hf).app B).hom =
    ((properSourceAmbientIso T X Y f).app B).hom ≫
      ((properTargetAmbientIso T X Y f hf).app B).inv at hm
  rw [hm]
  simp [properSourceAmbientIso, properTargetAmbientIso, Category.assoc]

/-- Any chosen compatible proper comparison differs from the canonical
ambient one by a genuine natural automorphism of the GLOBAL core push.
This statement has no regional extension hypothesis. -/
def properInclusionDefect (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f)
    (h : DualityFunctor.CompatibleIso
      ((T.push X Y f).comp (T.inclusionDuality Y).toDualityFunctor)
      ((T.inclusionDuality X).toDualityFunctor.comp
        (T.localTheory.proper X Y f hf).toDualityFunctor)) :
    (T.push X Y f).functor ≅ (T.push X Y f).functor :=
  ((Functor.whiskeringRight _ _ _).obj (T.inclusionDuality Y).functor).preimageIso
    (h.iso ≪≫ (nativeProperInclusionIso T X Y f hf).symm)

/-- The chosen comparison is the canonical one preceded by that actual
whole-source comparison defect. -/
theorem properInclusionDefect_component (X Y : TestSpace) (f : C(X.top, Y.top))
    (hf : IsProperMap f)
    (h : DualityFunctor.CompatibleIso
      ((T.push X Y f).comp (T.inclusionDuality Y).toDualityFunctor)
      ((T.inclusionDuality X).toDualityFunctor.comp
        (T.localTheory.proper X Y f hf).toDualityFunctor))
    (B : TestCategory X.top) :
    (h.iso.app B).hom =
      (T.inclusionDuality Y).functor.map
        ((properInclusionDefect T X Y f hf h).app B).hom ≫
      ((nativeProperInclusionIso T X Y f hf).app B).hom := by
  have hm := congrArg (fun a => a.app B)
    (((Functor.whiskeringRight _ _ _).obj (T.inclusionDuality Y).functor).map_preimage
      (h.iso.hom ≫ (nativeProperInclusionIso T X Y f hf).inv))
  change (T.inclusionDuality Y).functor.map
      ((properInclusionDefect T X Y f hf h).app B).hom =
    (h.iso.app B).hom ≫ ((nativeProperInclusionIso T X Y f hf).app B).inv at hm
  rw [hm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Coefficient transport of a compact source map using the canonical
ambient comparison, with no chosen compatible comparison. -/
def canonicalProperSourceMap (X : TestSpace) (g : C(X.top, X.top))
    (hg : IsProperMap g) (A : LocalCategory (T.localData X))
    (e : A ≅ (T.localTheory.proper X X g hg).functor.obj A)
    {B : TestCategory X.top} (b : (T.inclusionDuality X).functor.obj B ⟶ A) :
    (T.inclusionDuality X).functor.obj ((T.push X X g).functor.obj B) ⟶ A :=
  ((nativeProperInclusionIso T X X g hg).app B).hom ≫
    (T.localTheory.proper X X g hg).functor.map b ≫ e.inv

/-- The chosen source translation differs from coefficient transport
by exactly the genuine global core-push defect, before pushing further. -/
theorem properTranslatedSourceMap_defect (X : TestSpace) (g : C(X.top, X.top))
    (hg : IsProperMap g)
    (h : DualityFunctor.CompatibleIso
      ((T.push X X g).comp (T.inclusionDuality X).toDualityFunctor)
      ((T.inclusionDuality X).toDualityFunctor.comp
        (T.localTheory.proper X X g hg).toDualityFunctor))
    (A : LocalCategory (T.localData X))
    (e : A ≅ (T.localTheory.proper X X g hg).functor.obj A)
    {B : TestCategory X.top} (b : (T.inclusionDuality X).functor.obj B ⟶ A) :
    (h.iso.app B).hom ≫ (T.localTheory.proper X X g hg).functor.map b ≫ e.inv =
      (T.inclusionDuality X).functor.map
        ((properInclusionDefect T X X g hg h).app B).hom ≫
      canonicalProperSourceMap T X g hg A e b := by
  rw [properInclusionDefect_component T X X g hg h B]
  simp only [canonicalProperSourceMap, Category.assoc]

/-- The canonical translated source map is literally coefficient-one
transport in its given frame. This is an exact ambient equation. -/
theorem canonicalProperSourceMap_ambient (X : TestSpace) (g : C(X.top, X.top))
    (hg : IsProperMap g) (A : LocalCategory (T.localData X))
    (e : A ≅ (T.localTheory.proper X X g hg).functor.obj A)
    (K : Ambient X.top) (c : (localInclusion (T.localData X)).obj A ≅ K)
    (k : K ≅ (derivedPush (TopCat.ofHom g)).obj K)
    (he : (localInclusion (T.localData X)).map e.hom ≫
        ((T.localTheory.properUnderlying X X g hg).app A).hom ≫
        (derivedPush (TopCat.ofHom g)).map c.hom = c.hom ≫ k.hom)
    {B : TestCategory X.top} (b : (T.inclusionDuality X).functor.obj B ⟶ A) :
    (localInclusion (T.localData X)).map
        (canonicalProperSourceMap T X g hg A e b) ≫ c.hom =
      ((nativeInclusionAmbientIso T X).app ((T.push X X g).functor.obj B)).hom ≫
      ((T.underlyingPush X X g).app B).hom ≫
      (derivedPush (TopCat.ofHom g)).map
        (((nativeInclusionAmbientIso T X).app B).inv ≫
          (localInclusion (T.localData X)).map b ≫ c.hom) ≫ k.inv := by
  let J := localInclusion (T.localData X)
  let R := derivedPush (TopCat.ofHom g)
  let P := (T.localTheory.proper X X g hg).functor
  let I := (T.inclusionDuality X).functor
  let u := T.localTheory.properUnderlying X X g hg
  have he' : J.map e.inv ≫ c.hom = (u.app A).hom ≫ R.map c.hom ≫ k.inv := by
    apply (cancel_epi (J.mapIso e).hom).mp
    change J.map e.hom ≫ (J.map e.inv ≫ c.hom) =
      J.map e.hom ≫ ((u.app A).hom ≫ R.map c.hom ≫ k.inv)
    rw [← Category.assoc, ← J.map_comp, e.hom_inv_id, J.map_id, Category.id_comp]
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      congrArg (fun z => z ≫ k.inv) he.symm
  have hb : J.map (P.map b) ≫ (u.app A).hom =
      (u.app (I.obj B)).hom ≫ R.map (J.map b) := u.hom.naturality b
  simp only [canonicalProperSourceMap, Functor.map_comp, Category.assoc]
  change J.map ((nativeProperInclusionIso T X X g hg).app B).hom ≫
      J.map (P.map b) ≫ J.map e.inv ≫ c.hom = _
  rw [he', reassoc_of% hb]
  rw [← reassoc_of% (nativeProperInclusionIso_map T X X g hg B)]
  change J.map ((nativeProperInclusionIso T X X g hg).app B).hom ≫
      (u.app (I.obj B)).hom ≫ R.map (J.map b) ≫ R.map c.hom ≫ k.inv =
    J.map ((nativeProperInclusionIso T X X g hg).app B).hom ≫
      (u.app (I.obj B)).hom ≫
      R.map ((nativeInclusionAmbientIso T X).app B).hom ≫
      R.map ((nativeInclusionAmbientIso T X).app B).inv ≫
      R.map (J.map b) ≫ R.map c.hom ≫ k.inv
  simp only [← R.map_comp_assoc, Iso.hom_inv_id_assoc]

end
end Submission.hs304_concrete_character_measures.Descent
