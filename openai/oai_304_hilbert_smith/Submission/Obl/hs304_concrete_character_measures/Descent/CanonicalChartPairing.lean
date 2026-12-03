-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalChartPairing.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalChartAction
import Submission.Obl.hs304_concrete_character_measures.Descent.RestrictedCompositionMetric
import Submission.Obl.hs304_concrete_character_measures.Descent.OpenLiftPairings

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304CharacterRefinement
open Submission.Lib.HS304PuncturedDeck
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_regular_ball_global_form_normalization (map_pairing_block)
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartPairingDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartPairingCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance chartPairingLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance chartPairingSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X

section Algebra

universe u v u' v' u'' v''

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
    {V : Type u''} [Category.{v''} V] [Preadditive V] [HasShift V ℤ]
    {D : Duality C} {E : Duality B} {K : Duality V}

/-- Composing duality functors retains the literal pairing of the
successively mapped form. -/
theorem mapForm_comp_pairing_hom (F : DualityFunctor D E) (G : DualityFunctor E K)
    (A : D.Form) :
    ((F.comp G).mapForm A).pairing.hom = (G.mapForm (F.mapForm A)).pairing.hom := by
  simp only [DualityFunctor.mapForm, DualityFunctor.comp, DualityFunctor.compare,
    Iso.app_hom, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom,
    Functor.comp_map, Functor.map_comp, Category.assoc]

/-- The full pairing of classes carried through a fixed composition
comparison is the transported source block. -/
theorem composition_pairing_of_block (G : DualityFunctor D E)
    (F : DualityFunctor E K) (H : DualityFunctor D K)
    (κ : (G.comp F).functor ≅ H.functor) (A : E.Form)
    {C₀ B₀ : C} (a : G.functor.obj C₀ ⟶ A.obj) (b : G.functor.obj B₀ ⟶ A.obj)
    (z : C₀ ⟶ D.obj B₀)
    (hz : a ≫ A.pairing.hom ≫ E.map b = G.functor.map z ≫ (G.compare B₀).hom) :
    ((κ.app C₀).inv ≫ F.functor.map a) ≫ (F.mapForm A).pairing.hom ≫
        K.map ((κ.app B₀).inv ≫ F.functor.map b) =
      GlobalPairingBlocks.transportedBlock (G.comp F) H κ z := by
  calc
    _ = (κ.app C₀).inv ≫
        (F.functor.map a ≫ (F.mapForm A).pairing.hom ≫ K.map (F.functor.map b)) ≫
          K.map (κ.app B₀).inv := by simp only [K.map_comp, Category.assoc]
    _ = (κ.app C₀).inv ≫
        (F.functor.map (G.functor.map z ≫ (G.compare B₀).hom) ≫
          (F.compare (G.functor.obj B₀)).hom) ≫ K.map (κ.app B₀).inv := by
      rw [map_pairing_block, hz]
    _ = _ := by
      simp only [GlobalPairingBlocks.transportedBlock, DualityFunctor.comp,
        DualityFunctor.compare, Iso.app_hom, NatIso.ofComponents_hom_app, Iso.trans_hom,
        Functor.mapIso_hom, Functor.comp_map, Functor.map_comp, Category.assoc]

/-- Further native push or restriction carries the entire transported
block, including its ACTUAL dual argument and duality comparison. -/
theorem postcompose_transportedBlock (F G : DualityFunctor D E)
    (κ : F.functor ≅ G.functor) (R : DualityFunctor E K)
    {A B₀ : C} (p : A ⟶ D.obj B₀) :
    R.functor.map (GlobalPairingBlocks.transportedBlock F G κ p) ≫
        (R.compare (G.functor.obj B₀)).hom =
      GlobalPairingBlocks.transportedBlock (F.comp R) (G.comp R)
        (isoWhiskerRight κ R.functor) p := by
  simp only [GlobalPairingBlocks.transportedBlock, R.functor.map_comp,
    DualityFunctor.comp, DualityFunctor.compare, Iso.app_hom, NatIso.ofComponents_hom_app,
    Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
    Iso.app_inv, isoWhiskerRight_inv, whiskerRight_app, Category.assoc]
  erw [R.naturality (κ.app B₀).inv]
  rfl

end Algebra

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j) [IsIso (planeCoefficientMap T)]

/-- The exact native pairing of the canonical global chart lifts is the
transported whole-chart block, with both actual open-adjunction defects. -/
theorem canonicalLiftedSourceMap_pairing_block
    (C B : TestCategory (space D).top)
    (a : (T.inclusionDuality (space D)).functor.obj C ⟶ (sourceForm D T).obj)
    (b : (T.inclusionDuality (space D)).functor.obj B ⟶ (sourceForm D T).obj)
    (z : C ⟶ (T.duality (space D)).obj B)
    (hz : (T.inclusionDuality (space D)).functor.map z ≫
        ((T.inclusionDuality (space D)).toDualityFunctor.compare B).hom =
      a ≫ (sourceForm D T).pairing.hom ≫ (T.localTheory.duality (space D)).map b) :
    canonicalLiftedSourceMap D T a ≫ (D.form T).pairing.hom ≫
        (T.localTheory.duality (puncture D.target D.omitted)).map
          (canonicalLiftedSourceMap D T b) =
      GlobalPairingBlocks.transportedBlock
        (RestrictedComposition.iterated T D.chart (TestSpace.sphere (2 * j + 3))
          D.target D.inclusion D.map D.omitted)
        (nativePushDuality D T)
        (RestrictedComposition.comparison T D.chart (TestSpace.sphere (2 * j + 3))
          D.target D.inclusion D.map D.omitted)
        (((openAdjunctionDefect T (TestSpace.sphere (2 * j + 3)) (space D)
          D.inclusion D.inclusion_open).app C).inv ≫ z ≫
          (T.duality (space D)).map
            ((openAdjunctionDefect T (TestSpace.sphere (2 * j + 3)) (space D)
              D.inclusion D.inclusion_open).app B).inv) := by
  let S := TestSpace.sphere (2 * j + 3)
  let G := T.push (space D) S D.inclusion
  let F := T.push S D.target D.map
  let H := T.push (space D) D.target (map D)
  let R := restrictedCoreFunctor T D.target D.omitted
  let κ := nativeCompositionIso T (space D) S D.target D.inclusion D.map
  let p := (canonicalOpenSourceClassEquiv T S (space D) D.inclusion
    D.inclusion_open C (spherePlane T).obj).symm a
  let q := (canonicalOpenSourceClassEquiv T S (space D) D.inclusion
    D.inclusion_open B (spherePlane T).obj).symm b
  let δ := openAdjunctionDefect T S (space D) D.inclusion D.inclusion_open
  let z₀ := (δ.app C).inv ≫ z ≫ (T.duality (space D)).map (δ.app B).inv
  have hz' : (T.inclusionDuality (space D)).functor.map z ≫
      ((T.inclusionDuality (space D)).toDualityFunctor.compare B).hom =
      a ≫ (((T.inclusionDuality S).toDualityFunctor.comp
        (T.localTheory.restrict S (space D) D.inclusion D.inclusion_open).toDualityFunctor).mapForm
          (spherePlane T)).pairing.hom ≫ (T.localTheory.duality (space D)).map b := by
    rw [mapForm_comp_pairing_hom]
    exact hz
  have hp : p ≫ (spherePlane T).pairing.hom ≫ (T.duality S).map q =
      G.functor.map z₀ ≫ (G.compare B).hom :=
    canonicalOpen_lifts_pairing_block T S (space D) D.inclusion D.inclusion_open
      (spherePlane T) C B a b z hz'
  have hglobal := composition_pairing_of_block G F H κ (spherePlane T) p q z₀ hp
  have hform : (R.mapForm (F.mapForm (spherePlane T))).pairing.hom =
      (D.form T).pairing.hom :=
    mapForm_comp_pairing_hom (T.inclusionDuality D.target).toDualityFunctor
      (T.localTheory.restrict D.target (puncture D.target D.omitted)
        (punctureInclusion D.target D.omitted)
        (punctureInclusion_open D.target D.omitted)).toDualityFunctor
      (F.mapForm (spherePlane T))
  change R.functor.map ((κ.app C).inv ≫ F.functor.map p) ≫ (D.form T).pairing.hom ≫
    (T.localTheory.duality (puncture D.target D.omitted)).map
      (R.functor.map ((κ.app B).inv ≫ F.functor.map q)) = _
  rw [← hform]
  have hr := map_pairing_block R (F.mapForm (spherePlane T))
    ((κ.app C).inv ≫ F.functor.map p) ((κ.app B).inv ≫ F.functor.map q)
  exact hr.trans ((congrArg (fun w => R.functor.map w ≫
    (R.compare (H.functor.obj B)).hom) hglobal).trans
      (postcompose_transportedBlock (G.comp F) H κ R z₀))

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
