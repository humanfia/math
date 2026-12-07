-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/ChartTranslationComposition.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeChartMetric
import Submission.Obl.hs304_concrete_character_measures.Descent.NativeCompositionCoherence

/-! Identify the pre-puncture chart translation with the canonical native
composition comparison. All equality transports are objectwise. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304PuncturedDeck
open Submission.Lib.HS304CharacterRefinement Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartTranslationCompositionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartTranslationCompositionCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Equality of maps identifies their specified native pushes. The
components use object equalities, avoiding functor-valued Eq.rec. -/
def corePushMapEqIso {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f f' : C(X.top, Y.top)) (h : f = f') :
    (T.push X Y f).functor ≅ (T.push X Y f').functor :=
  NatIso.ofComponents
    (fun B => eqToIso (congrArg (fun k => (T.push X Y k).functor.obj B) h)) (by
      cases h
      intro B C b
      simp)

/-- The equality comparison is a compatible comparison, without a
choice of additional duality data. -/
def compatibleCorePushMapEq {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f f' : C(X.top, Y.top)) (h : f = f') :
    DualityFunctor.CompatibleIso (T.push X Y f) (T.push X Y f') where
  iso := corePushMapEqIso T X Y f f' h
  coherent B := by
    cases h
    simp [corePushMapEqIso]

/-- The underlying comparison for map equality is the corresponding
object equality of actual derived images. -/
theorem corePushMapEqIso_map {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f f' : C(X.top, Y.top)) (h : f = f') (B : TestCategory X.top) :
    (testInclusion Y.top).map ((corePushMapEqIso T X Y f f' h).app B).hom ≫
        ((T.underlyingPush X Y f').app B).hom =
      ((T.underlyingPush X Y f).app B).hom ≫
        eqToHom (congrArg
          (fun k => (derivedPush (TopCat.ofHom k)).obj B.obj) h) := by
  cases h
  simp [corePushMapEqIso]

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j)

theorem translation_map_eq :
    (map D).comp (D.translation : C(D.chart, D.chart)) = map D := by
  ext x
  exact D.invariant x

/-- The ambient translation comparison ends with the literal equality
transport of its derived target object. -/
theorem pushTranslationIso_hom (B : Ambient (space D).top) :
    ((pushTranslationIso D).app B).hom =
      (derivedPushforwardCompIso ℝ
        (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
        (TopCat.ofHom (map D))).inv.app B ≫
      eqToHom (congrArg
        (fun k => (derivedPush (TopCat.ofHom k)).obj B) (translation_map_eq D)) := by
  rfl

/-- The whole-target comparison is exactly canonical composition for
g followed by f, then the compatible identification f g = f. -/
theorem globalTranslationIso_eq_composition :
    globalTranslationIso D T =
      nativeCompositionIso T (space D) (space D) D.target
        (D.translation : C(D.chart, D.chart)) (map D) ≪≫
      corePushMapEqIso T (space D) D.target
        ((map D).comp (D.translation : C(D.chart, D.chart))) (map D)
        (translation_map_eq D) := by
  apply Iso.ext
  apply NatTrans.ext
  funext B
  apply (testInclusion D.target.top).map_injective
  apply (cancel_mono ((T.underlyingPush (space D) D.target (map D)).app B).hom).mp
  erw [globalTranslationIso_map]
  simp only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Functor.map_comp,
    Category.assoc]
  erw [corePushMapEqIso_map]
  erw [reassoc_of% (nativeComposition_hom_fac T (space D) (space D) D.target
    (D.translation : C(D.chart, D.chart)) (map D) B)]
  simpa only [Iso.app_hom, Category.assoc] using
    congrArg (fun k =>
      ((T.underlyingPush (space D) D.target (map D)).app
        ((T.push (space D) (space D)
          (D.translation : C(D.chart, D.chart))).functor.obj B)).hom ≫
        (derivedPush (TopCat.ofHom (map D))).map
          ((T.underlyingPush (space D) (space D)
            (D.translation : C(D.chart, D.chart))).app B).hom ≫ k)
      (pushTranslationIso_hom D B.obj)
  exact translation_map_eq D

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
