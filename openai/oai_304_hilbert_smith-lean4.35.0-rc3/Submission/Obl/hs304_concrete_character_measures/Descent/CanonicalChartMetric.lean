-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/CanonicalChartMetric.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalChartPairing
import Submission.Obl.hs304_concrete_character_measures.Descent.CanonicalLiftBlocks
import Submission.Obl.hs304_concrete_character_measures.Descent.PureSourceNorms
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding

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
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance chartMetricDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance chartMetricCore (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance chartMetricLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance chartMetricSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance chartMetricAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance chartMetricTestLinear (X : TopCat.{0}) :
    Linear ℝ (TestCategory X) := testLinear X
local instance chartMetricHomologyLinear (X : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf X) q
  change (DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (RealSheaf X) q).Linear ℝ
  infer_instance
local instance chartMetricOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : Topology.IsOpenEmbedding i) :
    (Submission.Lib.HS304TestTopology.openModuleRestriction ℝ i hi).Additive where
  map_add := by intros; rfl

namespace ChartDeck

variable {j : ℕ} (D : Data j) (T : Geometry j)

/-- The actual native chart push followed by puncturing is real-linear,
as is its fixed comparison with actual cochain restriction. -/
theorem nativePushDuality_linear : (nativePushDuality D T).functor.Linear ℝ := by
  let J := localInclusion (T.localData (puncture D.target D.omitted))
  let F := nativePush D T
  letI : (derivedPush (TopCat.ofHom (map D))).Linear ℝ :=
    Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear (TopCat.ofHom (map D))
  letI : (Submission.Lib.HS304TestTopology.openModuleRestriction ℝ
      (TopCat.ofHom (punctureInclusion D.target D.omitted))
      (punctureInclusion_open D.target D.omitted)).rightDerivedFunctorPlus.Linear ℝ :=
    Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction_linear
      D.target (puncture D.target D.omitted)
      (punctureInclusion D.target D.omitted) (punctureInclusion_open D.target D.omitted)
  letI : (F ⋙ J).Linear ℝ := Functor.linear_of_iso ℝ (nativePushCochainIso D T).symm
  refine ⟨fun f c => ?_⟩
  apply J.map_injective
  change (F ⋙ J).map (c • f) = c • (F ⋙ J).map f
  exact (F ⋙ J).map_smul c f

variable [IsIso (planeCoefficientMap T)]

/-- One nonzero factor compares every full canonical chart cutoff block
with its native whole-chart push block in H^q. Both slots are arbitrary
core objects; the factor is independent of the classes and their pairing. -/
theorem canonicalLiftedSourceMap_pairing_homology_factor (q : ℤ) :
    let H := localInclusion (T.localData (puncture D.target D.omitted)) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q
    ∃ w : ℝ, w ≠ 0 ∧ ∀ (C B : TestCategory (space D).top)
      (a : (T.inclusionDuality (space D)).functor.obj C ⟶ (sourceForm D T).obj)
      (b : (T.inclusionDuality (space D)).functor.obj B ⟶ (sourceForm D T).obj)
      (z : C ⟶ (T.duality (space D)).obj B)
      (_hz : (T.inclusionDuality (space D)).functor.map z ≫
          ((T.inclusionDuality (space D)).toDualityFunctor.compare B).hom =
        a ≫ (sourceForm D T).pairing.hom ≫ (T.localTheory.duality (space D)).map b),
      H.map (canonicalLiftedSourceMap D T a ≫ (D.form T).pairing.hom ≫
        (T.localTheory.duality (puncture D.target D.omitted)).map
          (canonicalLiftedSourceMap D T b)) =
      w • H.map ((nativePushDuality D T).functor.map z ≫
        ((nativePushDuality D T).compare B).hom) := by
  let S := TestSpace.sphere (2 * j + 3)
  let G := T.push (space D) S D.inclusion
  let Φ := nativePushDuality D T
  let H := localInclusion (T.localData (puncture D.target D.omitted)) ⋙
    DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q
  let δ := openAdjunctionDefect T S (space D) D.inclusion D.inclusion_open
  letI : G.functor.Linear ℝ := nativePush_linear T (space D) S D.inclusion
  letI : Φ.functor.Linear ℝ := nativePushDuality_linear D T
  letI : G.functor.Faithful :=
    (Submission.Obl.hs304_compact_form_lift.corePushFullyFaithful
      (TopCat.ofHom D.inclusion) D.inclusion_open.isEmbedding.isInducing G.functor
      (T.underlyingPush (space D) S D.inclusion)).faithful
  obtain ⟨s, hs, hsource⟩ := canonicalOpen_lifts_pairing_block_pos
    T D.chart D.connected S D.inclusion D.inclusion_open
  obtain ⟨k, hk, hcomp⟩ := RestrictedComposition.pairing_homology_factor T D.chart
    S D.target D.inclusion D.map D.omitted D.connected q
  refine ⟨k * s, mul_ne_zero hk hs.ne', ?_⟩
  intro C B a b z hz
  let z₀ := (δ.app C).inv ≫ z ≫ (T.duality (space D)).map (δ.app B).inv
  have hz' : (T.inclusionDuality (space D)).functor.map z ≫
      ((T.inclusionDuality (space D)).toDualityFunctor.compare B).hom =
      a ≫ (((T.inclusionDuality S).toDualityFunctor.comp
        (T.localTheory.restrict S (space D) D.inclusion D.inclusion_open).toDualityFunctor).mapForm
          (spherePlane T)).pairing.hom ≫ (T.localTheory.duality (space D)).map b := by
    rw [mapForm_comp_pairing_hom]
    exact hz
  have hpos := hsource (spherePlane T) (nativeCoefficientUnitIso D T) C B a b z hz'
  have hraw := canonicalOpen_lifts_pairing_block T S (space D)
    D.inclusion D.inclusion_open (spherePlane T) C B a b z hz'
  have hz₀ : z₀ = s • z := by
    apply G.functor.map_injective
    apply (cancel_mono (G.compare B).hom).mp
    have h₀ : G.functor.map z₀ ≫ (G.compare B).hom =
        s • (G.functor.map z ≫ (G.compare B).hom) := hraw.symm.trans hpos
    simpa only [G.functor.map_smul, Linear.smul_comp] using h₀
  have hblock := canonicalLiftedSourceMap_pairing_block D T C B a b z hz
  change _ = GlobalPairingBlocks.transportedBlock
    (RestrictedComposition.iterated T D.chart S D.target D.inclusion D.map D.omitted)
    Φ (RestrictedComposition.comparison T D.chart S D.target D.inclusion D.map D.omitted) z₀
      at hblock
  calc
    _ = H.map (GlobalPairingBlocks.transportedBlock
        (RestrictedComposition.iterated T D.chart S D.target D.inclusion D.map D.omitted)
        Φ (RestrictedComposition.comparison T D.chart S D.target D.inclusion D.map D.omitted)
        z₀) := congrArg H.map hblock
    _ = k • H.map (Φ.functor.map z₀ ≫ (Φ.compare B).hom) := hcomp C B z₀
    _ = (k * s) • H.map (Φ.functor.map z ≫ (Φ.compare B).hom) := by
      rw [hz₀, Φ.functor.map_smul, Linear.smul_comp]
      rw [H.map_smul, smul_smul]

end ChartDeck
end
end Submission.hs304_concrete_character_measures.Descent
