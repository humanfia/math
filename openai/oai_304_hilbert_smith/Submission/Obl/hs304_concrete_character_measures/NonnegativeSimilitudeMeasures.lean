import Submission.Obl.hs304_concrete_character_measures.NativeGeneratorSimilitudes
import Submission.Obl.hs304_concrete_character_measures.OddGeneratorSimilitudes
import Submission.Obl.hs304_concrete_character_measures.GeneratorMeasureReduction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CharacterLattice
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance nativePositiveDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance nativePositiveSheafLinear (Z : TopCat.{0}) : Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance nativePositiveLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance nativePositiveRetracts {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsStableUnderRetracts := L.retracts
local instance nativePositiveT2 (Z : TestSpace) : T2Space Z.top := testT2 Z

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))

local instance nativePositiveAction : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance nativePositiveContinuous : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction
local instance nativePositiveMetrizable : MetrizableSpace (OnePoint C.W) := C.metrizable
local instance nativePositivePlane : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance nativePositiveOrbit : IsIso C.orbitUnit := GeometricIsomorphisms.orbitUnit_isIso C
local instance nativePositiveKappa : IsIso (C.kappa T X t) := GeometricIsomorphisms.kappa_isIso T C X t

/-- Nonnegative full cohomological similitudes of the native generator
already preserve its entire evaluated pairing. -/
theorem nativeGenerator_preserves_of_nonnegative_similitude (q : ℤ) (c : ℝ) (hc : 0 ≤ c)
    (hgen : (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t)) =
      c • (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
          (spectralForm T C X t).pairing.hom) :
    (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
        (nativeGenerator T C X t ≫ (spectralForm T C X t).pairing.hom ≫
          (T.localTheory.duality (puncture X (t C.infinity))).map (nativeGenerator T C X t)) =
      (localInclusion (T.localData (puncture X (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X (t C.infinity)).top) q).map
          (spectralForm T C X t).pairing.hom := by
  exact eq_of_nonnegative_similitude_sign _ _ c hc hgen
    (nativeGenerator_similitude_sign T C X t q c hgen)

/-- The exact frozen character-measure conclusion needs only a
nonnegative full metric factor in each actual cohomology degree. -/
theorem characterMeasures_of_nonnegative_similitudes {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hG : ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
      (X : CompactTest) (t : C(C.Orbit, X.space.top)) (q : ℤ), ∃ c : ℝ, 0 ≤ c ∧
        (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
            (nativeGenerator T C X.space t ≫ (spectralForm T C X.space t).pairing.hom ≫
              (T.localTheory.duality (puncture X.space (t C.infinity))).map
                (nativeGenerator T C X.space t)) =
        c • (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
            (spectralForm T C X.space t).pairing.hom) : CharacterMeasures j (sphereGroup T) ρ := by
  apply characterMeasures_of_cohomologicalGenerator T ρ hρ
  intro p hp C hm X t q
  obtain ⟨c, hc, hg⟩ := hG p C X t q
  exact nativeGenerator_preserves_of_nonnegative_similitude T C X.space t q c hc hg

/-- For odd primes the sign is discharged by the actual character
spectrum; nonnegativity is required only at the prime two. -/
theorem characterMeasures_of_similitudes_with_two_nonnegative {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hG : ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
      (X : CompactTest) (t : C(C.Orbit, X.space.top)) (q : ℤ), ∃ c : ℝ, (p = 2 → 0 ≤ c) ∧
        (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
            (nativeGenerator T C X.space t ≫ (spectralForm T C X.space t).pairing.hom ≫
              (T.localTheory.duality (puncture X.space (t C.infinity))).map
                (nativeGenerator T C X.space t)) =
        c • (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
          DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
            (spectralForm T C X.space t).pairing.hom) : CharacterMeasures j (sphereGroup T) ρ := by
  apply characterMeasures_of_cohomologicalGenerator T ρ hρ
  intro p hp C hm X t q
  obtain ⟨c, hc, hg⟩ := hG p C X t q
  by_cases hp2 : p = 2
  · exact nativeGenerator_preserves_of_nonnegative_similitude T C X.space t q c (hc hp2) hg
  · exact nativeGenerator_preserves_of_odd_similitude T C X.space t
      ((Fact.out : p.Prime).odd_of_ne_two hp2) q c hg

end
end Submission.Obl.hs304_concrete_character_measures
