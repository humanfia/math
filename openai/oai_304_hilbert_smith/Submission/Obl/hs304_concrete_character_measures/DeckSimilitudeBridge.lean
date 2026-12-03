import Submission.Obl.hs304_concrete_character_measures.NonnegativeSimilitudeMeasures
import Submission.Obl.hs304_concrete_character_measures.DeckMeasureReduction
import Submission.Obl.hs304_concrete_character_measures.DeckRegionTopology
import Submission.Obl.hs304_connected_open_square_plane_transport

/-!
The frozen o166 conclusion from a NONNEGATIVE full cohomological similitude
factor of the actual native deck action on the exact punctured form.

`DeckMetricFactor` is shaped like o247 (every square deck datum over a
compact target with contractible open basis); `DescentMetricFactor` is
shaped like o254 (it also receives the proper projection, the cartesian
translation square and the chart plane isometry). The o247 glue (region
topology and accepted o253) turns the second into the first, and accepted
o248 (`nativeGenerator_eq_chartDeck`) with the definitional
`puncturedDeck_form` turns the first into the premise of
`characterMeasures_of_nonnegative_similitudes`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

noncomputable section

local instance deckBridgeDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance deckBridgeCore (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance deckBridgeLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance deckBridgeSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance deckBridgePlane {j : ℕ} (T : Geometry j) : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance deckBridgeOrbit {j p : ℕ} [Fact p.Prime] (C : Chart j p) : IsIso C.orbitUnit :=
  GeometricIsomorphisms.orbitUnit_isIso C
local instance deckBridgeKappa {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.kappa T X t) :=
  GeometricIsomorphisms.kappa_isIso T C X t

/-- Every square deck datum over a compact target with contractible open
basis has, in every degree, a nonnegative full similitude factor of its
actual native action on its exact punctured form, actual dual included. -/
def DeckMetricFactor {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (D : Data j) [CompactSpace D.target.top]
    (_ : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis D.target.top) (q : ℤ),
    ∃ c : ℝ, 0 ≤ c ∧
      (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (D.nativeEnd T ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T)) =
      c • (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (D.form T).pairing.hom

/-- The same premise with the further data of o254: proper projection,
cartesian translation square and the chart plane isometry. -/
def DescentMetricFactor {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (D : Data j) [CompactSpace D.target.top]
    (_ : Submission.Lib.HS304TestTopology.HasContractibleOpenBasis D.target.top)
    (_ : IsProperMap D.projection)
    (_ : IsPullback
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(D.region.top, D.chart)))
      (TopCat.ofHom (D.regionTranslation : C(D.region.top, D.region.top)))
      (TopCat.ofHom (D.translation : C(D.chart, D.chart)))
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(D.region.top, D.chart))))
    (A : (T.localTheory.duality (TestSpace.euclideanOpen (2 * j + 3) D.chart)).Form)
    (_ : A = (T.localTheory.restrict (TestSpace.sphere (2 * j + 3))
      (TestSpace.euclideanOpen (2 * j + 3) D.chart) D.inclusion
        D.inclusion_open).toDualityFunctor.mapForm
          ((T.inclusionDuality (TestSpace.sphere (2 * j + 3))).toDualityFunctor.mapForm
            (spherePlane T)))
    (c : (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) D.chart))).obj A.obj ≅
      Chart.coefficient (TestSpace.euclideanOpen (2 * j + 3) D.chart).top)
    (e : A.Isometry ((T.localTheory.proper (TestSpace.euclideanOpen (2 * j + 3) D.chart)
      (TestSpace.euclideanOpen (2 * j + 3) D.chart) (D.translation : C(D.chart, D.chart))
        (Homeomorph.isProperMap D.translation)).toDualityFunctor.mapForm A))
    (_ : (localInclusion (T.localData (TestSpace.euclideanOpen (2 * j + 3) D.chart))).map
        e.iso.hom ≫
      ((T.localTheory.properUnderlying (TestSpace.euclideanOpen (2 * j + 3) D.chart)
        (TestSpace.euclideanOpen (2 * j + 3) D.chart) (D.translation : C(D.chart, D.chart))
          (Homeomorph.isProperMap D.translation)).app A.obj).hom ≫
      (derivedPush (TopCat.ofHom (D.translation : C(D.chart, D.chart)))).map c.hom =
      c.hom ≫ @Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ inferInstance
        Submission.Lib.HS304SheafCharacters.realComplexPlaneModule
        (TestSpace.euclideanOpen (2 * j + 3) D.chart).top
        (TestSpace.euclideanOpen (2 * j + 3) D.chart).top
        (derivedChoice (TestSpace.euclideanOpen (2 * j + 3) D.chart).top)
        (derivedChoice (TestSpace.euclideanOpen (2 * j + 3) D.chart).top)
        (TopCat.ofHom (D.translation : C(D.chart, D.chart))))
    (q : ℤ),
    ∃ c : ℝ, 0 ≤ c ∧
      (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (D.nativeEnd T ≫ (D.form T).pairing.hom ≫
            (T.localTheory.duality (puncture D.target D.omitted)).map (D.nativeEnd T)) =
      c • (localInclusion (T.localData (puncture D.target D.omitted)) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture D.target D.omitted).top) q).map
          (D.form T).pairing.hom

/-- The o247 glue: region topology and the accepted chart plane transport
supply the further data of o254. -/
theorem deckMetricFactor_of_descent {j : ℕ} (T : Geometry j) (h : DescentMetricFactor T) :
    DeckMetricFactor T := by
  intro D _ hbasis q
  let S := TestSpace.sphere (2 * j + 3)
  let W := TestSpace.euclideanOpen (2 * j + 3) D.chart
  let A := (T.localTheory.restrict S W D.inclusion D.inclusion_open).toDualityFunctor.mapForm
    ((T.inclusionDuality S).toDualityFunctor.mapForm (spherePlane T))
  obtain ⟨c, e, he⟩ := Submission.hs304_connected_open_square_plane_transport j T D.chart
    D.connected D.inclusion D.inclusion_open D.translation D.square A rfl
  exact h D hbasis (DeckRegion.regionProjection_proper D)
    (DeckRegion.regionTranslation_isPullback D) A rfl c e he q

end
end Submission.Obl.hs304_concrete_character_measures
