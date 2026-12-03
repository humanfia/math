import Submission.Obl.hs304_concrete_character_measures.WeakAssembly
import Submission.Obl.hs304_concrete_character_measures.NativeGeneratorCohomology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304CharacterLattice
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

noncomputable section

local instance generatorReductionDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance generatorReductionLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance generatorReductionPlane {j : ℕ} (T : Geometry j) : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance generatorReductionOrbit {j p : ℕ} [Fact p.Prime] (C : Chart j p) : IsIso C.orbitUnit :=
  GeometricIsomorphisms.orbitUnit_isIso C
local instance generatorReductionKappa {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.kappa T X t) :=
  GeometricIsomorphisms.kappa_isIso T C X t

/-- The full pairing expression is evaluated, so this premise includes the
actual dual argument and does not assume that duality preserves ghosts. -/
def CohomologicalGeneratorPreservation {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X : CompactTest) (t : C(C.Orbit, X.space.top)) (q : ℤ),
    (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
        (nativeGenerator T C X.space t ≫ (spectralForm T C X.space t).pairing.hom ≫
          (T.localTheory.duality (puncture X.space (t C.infinity))).map
            (nativeGenerator T C X.space t)) =
      (localInclusion (T.localData (puncture X.space (t C.infinity))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X.space (t C.infinity)).top) q).map
          (spectralForm T C X.space t).pairing.hom

/-- The checked character-resolvent argument supplies precisely the
evaluated adjoints consumed by the corrected measure construction. -/
theorem evaluatedAdjoints_of_cohomologicalGenerator {j : ℕ} (T : Geometry j)
    (hG : CohomologicalGeneratorPreservation T) : EvaluatedAdjointExistence T := by
  intro p hp C hmet X t E
  exact nativeAdjointEvaluation_projector_of_generator_cohomology T C X.space t
    (fun q => hG p C X t q) E

/-- The exact frozen o166 conclusion only needs the generator's actual
cohomological metric identity, rather than equality of derived pairings. -/
theorem characterMeasures_of_cohomologicalGenerator {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hG : CohomologicalGeneratorPreservation T) : CharacterMeasures j (sphereGroup T) ρ :=
  characterMeasures_of_evaluatedAdjoints T ρ hρ
    (evaluatedAdjoints_of_cohomologicalGenerator T hG)

end
end Submission.Obl.hs304_concrete_character_measures
