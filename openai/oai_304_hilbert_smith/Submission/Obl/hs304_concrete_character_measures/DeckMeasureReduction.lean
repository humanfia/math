import Submission.Obl.hs304_concrete_character_measures.GeneratorMeasureReduction
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304PuncturedDeck Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

noncomputable section

local instance deckMeasureDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance deckMeasureLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance deckMeasurePlane {j : ℕ} (T : Geometry j) : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance deckMeasureOrbit {j p : ℕ} [Fact p.Prime] (C : Chart j p) : IsIso C.orbitUnit :=
  GeometricIsomorphisms.orbitUnit_isIso C
local instance deckMeasureKappa {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.kappa T X t) :=
  GeometricIsomorphisms.kappa_isIso T C X t

/-- The accepted exact orbit/deck equality lifts through the full native
inclusion. No comparison with a chosen geometric isometry occurs. -/
theorem nativeGenerator_eq_chartDeck {j p : ℕ} [Fact p.Prime] (T : Geometry j)
    (C : Chart j p) [MetrizableSpace C.Orbit] (X : CompactTest)
    (t : C(C.Orbit, X.space.top)) :
    nativeGenerator T C X.space t = (ofChart C X.space t).nativeEnd T := by
  let J := localInclusion (T.localData (puncture X.space (t C.infinity)))
  have h := Submission.hs304_orbit_generator_eq_punctured_deck j T p C X t
  apply J.map_injective
  dsimp only [nativeGenerator, nativeOrbitEnd]
  rw [Functor.map_preimage]
  exact h.symm

/-- Only the FULL cohomological metric of the actual chart deck action is
needed. The accepted puncturedDeck_form identifies Data.form with this
spectralForm. The premise includes its actual dual argument. -/
def CohomologicalChartDeckPreservation {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X : CompactTest) (t : C(C.Orbit, X.space.top)),
    let D := ofChart C X.space t
    ∀ q : ℤ,
      (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
          (D.nativeEnd T ≫ (spectralForm T C X.space t).pairing.hom ≫
            (T.localTheory.duality (puncture X.space (t C.infinity))).map (D.nativeEnd T)) =
      (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
          (spectralForm T C X.space t).pairing.hom

/-- The exact accepted equality transfers the full metric, including the
dual side, from the chart deck to the literal orbit generator. -/
theorem generatorPreservation_of_chartDeck {j : ℕ} (T : Geometry j)
    (hD : CohomologicalChartDeckPreservation T) : CohomologicalGeneratorPreservation T := by
  intro p hp C hmet X t q
  have h := hD p C X t q
  simpa only [nativeGenerator_eq_chartDeck T C X t] using h

/-- The exact frozen o166 conclusion follows from this single geometric
cohomological chart-deck premise. All measure laws are discharged. -/
theorem characterMeasures_of_chartDeck {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hD : CohomologicalChartDeckPreservation T) : CharacterMeasures j (sphereGroup T) ρ :=
  characterMeasures_of_cohomologicalGenerator T ρ hρ
    (generatorPreservation_of_chartDeck T hD)

end
end Submission.Obl.hs304_concrete_character_measures
