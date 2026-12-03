import Submission.Obl.hs304_concrete_character_measures.DeckSimilitudeBridge

/-!
The frozen o166 conclusion from nonnegative deck similitude factors.

The conversion between `(ofChart C X t).form T` and `spectralForm T C X t`
is definitional but expensive when it is forced through a rewrite of the
native generator. As in x1309's `DeckMeasureReduction`, the statement is
first instantiated at `ofChart` in the mixed form (native deck action,
spectral pairing), which elaborates quickly, and only then is the native
generator rewritten by `simpa`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

noncomputable section

local instance deckSimDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance deckSimLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance deckSimSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance deckSimPlane {j : ℕ} (T : Geometry j) : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance deckSimOrbit {j p : ℕ} [Fact p.Prime] (C : Chart j p) : IsIso C.orbitUnit :=
  GeometricIsomorphisms.orbitUnit_isIso C
local instance deckSimKappa {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.kappa T X t) :=
  GeometricIsomorphisms.kappa_isIso T C X t

/-- The deck premise at the actual charts, in the mixed form of
`CohomologicalChartDeckPreservation`, with a nonnegative factor. -/
def ChartDeckMetricFactor {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X : CompactTest) (t : C(C.Orbit, X.space.top)) (q : ℤ),
    let D := ofChart C X.space t
    ∃ c : ℝ, 0 ≤ c ∧
      (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
          (D.nativeEnd T ≫ (spectralForm T C X.space t).pairing.hom ≫
            (T.localTheory.duality (puncture X.space (t C.infinity))).map (D.nativeEnd T)) =
      c • (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
          (spectralForm T C X.space t).pairing.hom

theorem chartDeckMetricFactor_of_deck {j : ℕ} (T : Geometry j) (h : DeckMetricFactor T) :
    ChartDeckMetricFactor T := by
  intro p hp C hm X t q D
  exact @h (ofChart C X.space t) X.compact X.basis q

theorem characterMeasures_of_chartDeckMetricFactor {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ) (h : ChartDeckMetricFactor T) :
    CharacterMeasures j (sphereGroup T) ρ := by
  apply characterMeasures_of_nonnegative_similitudes T ρ hρ
  intro p hp C hm X t q
  have hf := h p C X t q
  simpa only [nativeGenerator_eq_chartDeck T C X t] using hf

/-- The frozen o166 conclusion from the o247-shaped premise. -/
theorem characterMeasures_of_deckMetricFactor {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ) (h : DeckMetricFactor T) :
    CharacterMeasures j (sphereGroup T) ρ :=
  characterMeasures_of_chartDeckMetricFactor T ρ hρ (chartDeckMetricFactor_of_deck T h)

/-- The frozen o166 conclusion from the o254-shaped premise. -/
theorem characterMeasures_of_descentMetricFactor {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ) (h : DescentMetricFactor T) :
    CharacterMeasures j (sphereGroup T) ρ :=
  characterMeasures_of_deckMetricFactor T ρ hρ (deckMetricFactor_of_descent T h)

end
end Submission.Obl.hs304_concrete_character_measures
