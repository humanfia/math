-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/NativeCompositionCoherence.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_compact_character_class_covariance.NativeComposition
import Submission.Obl.hs304_compact_character_class_covariance.Canonical.DerivedPushforwardCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_compact_character_class_covariance

noncomputable section

local instance compositionCoherenceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance compositionCoherenceCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

variable {j : ℕ} (T : Geometry j) (X Y Z V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)) (h : C(Z.top, V.top))

/-- The native composition square, retaining its canonical ambient
composition rather than choosing a compatible witness. -/
theorem nativeComposition_hom_fac (B : TestCategory X.top) :
    (testInclusion Z.top).map ((nativeCompositionIso T X Y Z f g).app B).hom ≫
        ((T.underlyingPush X Z (g.comp f)).app B).hom =
      ((T.underlyingPush Y Z g).app ((T.push X Y f).functor.obj B)).hom ≫
        (derivedPush (TopCat.ofHom g)).map ((T.underlyingPush X Y f).app B).hom ≫
        (derivedPushforwardCompIso ℝ (TopCat.ofHom f) (TopCat.ofHom g)).inv.app B.obj := by
  erw [nativeCompositionIso_hom]
  simp only [nativeCompositionAmbientIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.symm_hom, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  simp [Category.assoc]

/-- The actual native composition comparisons satisfy associativity.
No duality compatibility of these pinned comparisons is asserted. -/
theorem nativeComposition_hom_assoc (B : TestCategory X.top) :
    (T.push Z V h).functor.map ((nativeCompositionIso T X Y Z f g).app B).hom ≫
        ((nativeCompositionIso T X Z V (g.comp f) h).app B).hom =
      ((nativeCompositionIso T Y Z V g h).app ((T.push X Y f).functor.obj B)).hom ≫
        ((nativeCompositionIso T X Y V f (h.comp g)).app B).hom := by
  apply (testInclusion V.top).map_injective
  apply (cancel_mono ((T.underlyingPush X V (h.comp (g.comp f))).app B).hom).mp
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  erw [nativeComposition_hom_fac, nativeComposition_hom_fac]
  erw [reassoc_of% ((T.underlyingPush Z V h).hom.naturality
    ((nativeCompositionIso T X Y Z f g).app B).hom)]
  erw [← (derivedPush (TopCat.ofHom h)).map_comp_assoc, nativeComposition_hom_fac]
  simp only [(derivedPush (TopCat.ofHom h)).map_comp, Category.assoc]
  erw [Canonical.Sheaves.derivedPushforwardCompIso_inv_assoc ℝ
    (TopCat.ofHom f) (TopCat.ofHom g) (TopCat.ofHom h) B.obj]
  erw [reassoc_of% ((derivedPushforwardCompIso ℝ (TopCat.ofHom g)
    (TopCat.ofHom h)).inv.naturality ((T.underlyingPush X Y f).app B).hom)]
  erw [← reassoc_of% (nativeComposition_hom_fac T Y Z V g h
    ((T.push X Y f).functor.obj B))]
  rfl

end
end Submission.hs304_concrete_character_measures.Descent
